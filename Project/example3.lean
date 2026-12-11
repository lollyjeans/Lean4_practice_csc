import AffineSafe

/-!
NOTE: the following code was written by AI
-/

structure CompilerState where
  rFree      : ℤ  -- Free general-purpose registers
  rLive      : ℤ  -- Live allocated value registers
  rSaved     : ℤ  -- Callee-saved registers pushed to stack
  rScratch   : ℤ  -- Reserved codegen scratch registers
  sp         : ℤ  -- Stack pointer byte address (grows downward from 65536)
  fp         : ℤ  -- Frame pointer byte address
  localSlots : ℤ  -- Active 8-byte local/spill slots in current frame
  frameBytes : ℤ  -- Total bytes allocated below fp
  callDepth  : ℤ  -- Active call-stack nesting depth
  heapFree   : ℤ  -- Free 32-byte heap blocks in arena
  heapYoung  : ℤ  -- Young-generation live blocks
  heapOld    : ℤ  -- Tenured old-generation live blocks
  heapBytes  : ℤ  -- Total live allocated heap bytes

inductive IRInstr
  | allocReg | freeReg | claimScratch | releaseScratch | swapLiveScratch
  | pushCalleeSave | popCalleeSave | spillLocal | reloadLocal | unrollLocals
  | callFrame | retFrame
  | allocObj | promoteBlock | minorGC | sweepYoung

def compilerInit : CompilerState :=
  ⟨12, 2, 0, 2, 65536, 65536, 0, 0, 0, 1024, 0, 0, 0⟩

def compilerStep (s : CompilerState) (m : IRInstr) (s' : CompilerState) : Prop :=
  match m with
  | .allocReg =>
    s'.rFree = s.rFree - 1 ∧ s'.rLive = s.rLive + 1 ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .freeReg =>
    s'.rFree = s.rFree + 1 ∧ s'.rLive = s.rLive - 1 ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .claimScratch =>
    s'.rFree = s.rFree - 1 ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch + 1 ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .releaseScratch =>
    s'.rFree = s.rFree + 1 ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch - 1 ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .swapLiveScratch =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rScratch ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rLive ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .pushCalleeSave =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive - 1 ∧ s'.rSaved = s.rSaved + 1 ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp - 8 ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes + 8 ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .popCalleeSave =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive + 1 ∧ s'.rSaved = s.rSaved - 1 ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp + 8 ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes - 8 ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .spillLocal =>
    s'.rFree = s.rFree + 1 ∧ s'.rLive = s.rLive - 1 ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp - 8 ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots + 1 ∧ s'.frameBytes = s.frameBytes + 8 ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .reloadLocal =>
    s'.rFree = s.rFree - 1 ∧ s'.rLive = s.rLive + 1 ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp + 8 ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots - 1 ∧ s'.frameBytes = s.frameBytes - 8 ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .unrollLocals =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp - 8 * s.localSlots ∧ s'.fp = s.fp ∧ s'.localSlots = 2 * s.localSlots ∧ s'.frameBytes = s.frameBytes + 8 * s.localSlots ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .callFrame =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp - 16 ∧ s'.fp = s.fp - 16 ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth + 1 ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .retFrame =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp + 16 ∧ s'.fp = s.fp + 16 ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth - 1 ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes
  | .allocObj =>
    s'.rFree = s.rFree - 1 ∧ s'.rLive = s.rLive + 1 ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree - 1 ∧ s'.heapYoung = s.heapYoung + 1 ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes + 32
  | .promoteBlock =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = s.heapYoung - 1 ∧ s'.heapOld = s.heapOld + 1 ∧ s'.heapBytes = s.heapBytes
  | .minorGC =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree ∧ s'.heapYoung = 0 ∧ s'.heapOld = s.heapOld + s.heapYoung ∧ s'.heapBytes = s.heapBytes
  | .sweepYoung =>
    s'.rFree = s.rFree ∧ s'.rLive = s.rLive ∧ s'.rSaved = s.rSaved ∧ s'.rScratch = s.rScratch ∧
    s'.sp = s.sp ∧ s'.fp = s.fp ∧ s'.localSlots = s.localSlots ∧ s'.frameBytes = s.frameBytes ∧ s'.callDepth = s.callDepth ∧
    s'.heapFree = s.heapFree + s.heapYoung ∧ s'.heapYoung = 0 ∧ s'.heapOld = s.heapOld ∧ s'.heapBytes = s.heapBytes - 32 * s.heapYoung

def compilerLTS : Cslib.LTS CompilerState IRInstr := ⟨compilerStep⟩

/-- Four backend/runtime memory-safety bugs:
    1. Register pool leak (`17` vs `16` physical registers)                   -> Step 5 Test 1
    2. Stack-pointer misalignment (couples callDepth, localSlots, rSaved, sp) -> Step 5 Test 2
    3. Heap arena byte-accounting corruption (`32704` vs `32768` bytes)       -> Step 5 Test 1
    4. Post-GC live-byte mismatch (`heapYoung = 0, heapFree = 900`)           -> Step 5 Test 2 -/

def CompilerBug (s : CompilerState) : Prop :=
  (s.rFree + s.rLive + s.rSaved + s.rScratch = 17) ∨
  (s.callDepth = 4 ∧ s.localSlots = 5 ∧ s.rSaved = 3 ∧ s.sp ≠ 65408) ∨
  (s.heapBytes + 32 * s.heapFree = 32704) ∨
  (s.heapYoung = 0 ∧ s.heapFree = 900 ∧ s.heapBytes ≠ 3968)

theorem compiler_runtime_safe (s : CompilerState) : compilerLTS.CanReach compilerInit s → ¬CompilerBug s := by (
    affine_safe
)
