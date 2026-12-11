import Lean
import Mathlib
import Cslib

/-!
NOTE: the following code was written by AI
-/

/-! ### 1. Inductive Safety & Classical Negation Lemmas (Steps 4 & 5b) -/

/-- Step 4 (Inductive Safety Principle):
    If `inv` holds at `init` and is preserved by every transition `lts.Tr`,
    then `inv` holds at every reachable state `s`, reducing safety `P` to `inv s → P`. -/
theorem lts_safe {S M : Type} {lts : Cslib.LTS S M} {init s : S} {P : Prop}
    (inv : S → Prop) (h : lts.CanReach init s)
    (h_init : inv init) (h_step : ∀ u m v, inv u → lts.Tr u m v → inv v)
    (h_safe : inv s → P) : P := by
  have go : ∀ {a tr b}, lts.MTr a tr b → inv a → inv b := by
    intro a tr b hm
    induction hm
    · exact id
    · intro ha; exact ‹inv _ → inv _› (h_step _ _ _ ha ‹lts.Tr _ _ _›)
  rcases h with ⟨_, hm⟩
  exact h_safe (go hm h_init)

/-- Classical De Morgan rewrite used in Step 5b to convert `¬(P ∧ Q)` into `¬P ∨ ¬Q`
    before splitting DNF clauses in Lean's kernel. -/
theorem affine_safe_not_and_or {P Q : Prop} : ¬(P ∧ Q) ↔ ¬P ∨ ¬Q :=
  ⟨fun h => (Classical.em P).elim (fun hp => .inr fun hq => h ⟨hp, hq⟩) .inl,
   fun h ⟨hp, hq⟩ => h.elim (· hp) (· hq)⟩

/-! ### 2. Affine-Hull & Matrix Rank Algorithms over ℚ (Steps 2, 3 & 5a) -/

/-- Matrix product `G * T` over `ℚ`, where rows of `G` represent homogeneous states `[1, x₁, …, xₙ]`. -/
private def matMul (G T : List (List ℚ)) : List (List ℚ) :=
  G.map fun r => (List.range T.length).map fun j =>
    (List.zipWith (fun a row => a * row.getD j 0) r T).foldl (· + ·) 0

/-- Reduced Row Echelon Form (RREF) over `ℚ` across `cols` columns; returns only nonzero pivot rows. -/
private def rref (cols : ℕ) (rows : List (List ℚ)) : List (List ℚ) :=
  ((List.range cols).foldl (fun (done, rem) col =>
    match rem.find? (·.getD col 0 != 0) with
    | none => (done, rem)
    | some piv =>
      let piv' := piv.map (· / piv.getD col 0)
      let elim r := let f := r.getD col 0; if f == 0 then r else List.zipWith (· - f * ·) r piv'
      (piv' :: done.map elim, (rem.erase piv).map elim))
    ([], rows)).1.reverse

/-- Step 2 (Affine-Hull Synthesis):
    Starts from `G = rref([1 :: s0])` and repeatedly stacks `G * T` for every transition matrix `T`,
    reducing via `rref` until reaching a fixed point (at most `n + 1` iterations). -/
private def affineHull (n : ℕ) (s0 : List ℚ) (Ts : List (List (List ℚ))) : List (List ℚ) := Id.run do
  let mut G := rref (n + 1) [1 :: s0]
  for _ in List.range (n + 1) do
    let prev := G
    for T in Ts do G := rref (n + 1) (G ++ matMul G T)
    if G == prev then break
  return G

/-- Step 3a (Rational Nullspace Extraction):
    Computes a basis matrix `W ∈ ℚ^{q × (n+1)}` for `ker(G)` from the non-pivot (free) columns of RREF `G`.
    Every row `w` of `W` satisfies `w · [1, x₁, …, xₙ]ᵀ = 0` on all reachable states. -/
private def kernelBasisQ (n : ℕ) (G : List (List ℚ)) : List (List ℚ) :=
  let pivs := G.filterMap fun row => (row.zipIdx.find? (·.1 != 0)).map fun (_, p) => (p, row)
  ((List.range (n + 1)).filter fun f => !pivs.any (·.1 == f)).map fun f =>
    (List.range (n + 1)).map fun i =>
      if i == f then (1 : ℚ)
      else match pivs.find? (·.1 == i) with | some (_, r) => -r.getD f 0 | none => 0

/-- Step 3b (Integer Scaling):
    Multiplies each row of `W` by the LCM of its denominators to obtain exact `ℤ` coefficients for `φ_M`. -/
private def scaleToInt (W : List (List ℚ)) : List (List ℤ) :=
  W.map fun w =>
    let lcm := w.foldl (fun acc q => Nat.lcm acc q.den) 1
    w.map fun q => q.num * ((lcm / q.den : ℕ) : ℤ)

/-- Step 5a (Rational Rank Decision Procedure):
    Given invariant matrix `W` and DNF bad-state clauses `(E, D)` (equality matrix `E`, disequality matrix `D`),
    returns `true` (`SAFE`) iff every clause is refuted by either:
    1. Equality inconsistency: `rank(M) ≠ rank(M_x)` where `M = stack(W, E)` and `M_x` drops column 0; or
    2. Forced disequality: some row `d ∈ D` satisfies `rank(stack(M, d)) = rank(M)` (forcing `d = 0`). -/
private def step5Check (n : ℕ) (W : List (List ℚ)) (cs : List (List (List ℚ) × List (List ℚ))) : Bool :=
  let rank c M := (rref c M).length
  cs.all fun (E, D) =>
    let M := W ++ E; let rM := rank (n + 1) M
    rM != rank n (M.map (·.drop 1)) || D.any fun d => rank (n + 1) (M ++ [d]) == rM

/-! ### 3. Lean Expr Parsing (Steps 1 & 5a) and Proof Certification (Steps 4 & 5b) -/

open Lean Meta Elab Tactic

/-- Resolves a state field projection `target.<field>` (either `.proj` or accessor `.app`) to its 0-based index. -/
private def fieldIdx? (st : Name) (fs : Array Name) (target e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .proj _ i o => if o.consumeMData == target then some i else none
  | .app f o => if o.consumeMData == target then
      f.consumeMData.constName?.bind fun nm => fs.findIdx? (st ++ · == nm)
    else none
  | _ => none

/-- Extracts a concrete natural-number literal from a Lean expression. -/
private partial def parseNat (e : Expr) : MetaM ℕ := do
  let e := e.consumeMData
  if let .lit (.natVal n) := e then return n
  if e.isConstOf ``Nat.zero then return 0
  if e.isAppOfArity ``Nat.succ 1 then return (← parseNat e.appArg!) + 1
  if let .lit (.natVal n) := ← whnf e then return n
  throwError "affine_safe: expected integer literal, got `{e}`"

/-- Parses an affine `ℤ` expression over optional state variable `sv?` into `(c₀, [c₁, …, cₙ])` over `ℚ`. -/
private partial def parseAffine (st : Name) (fs : Array Name) (sv? : Option Expr) (e : Expr) :
    MetaM (ℚ × List ℚ) := do
  let z := List.replicate fs.size (0 : ℚ); let e := e.consumeMData; let go := parseAffine st fs sv?
  if let some i := sv?.bind (fieldIdx? st fs · e) then return (0, z.set i 1)
  if e.isAppOfArity ``OfNat.ofNat 3 then return ((← parseNat e.getAppArgs[1]! : ℚ), z)
  if e.isAppOfArity ``Int.ofNat 1 then return ((← parseNat e.appArg! : ℚ), z)
  if e.isAppOfArity ``Int.negSucc 1 then return (-((← parseNat e.appArg!) + 1 : ℚ), z)
  if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Int.neg 1 then
    let (c, v) ← go e.appArg!; return (-c, v.map (-·))
  let bin? n6 n4 n2 :=
    if e.isAppOfArity n6 6 then some (e.getAppArgs[4]!, e.getAppArgs[5]!)
    else if e.isAppOfArity n4 4 then some (e.getAppArgs[2]!, e.getAppArgs[3]!)
    else if e.isAppOfArity n2 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!) else none
  if let some (a, b) := bin? ``HAdd.hAdd ``Add.add ``Int.add then
    let (c1, v1) ← go a; let (c2, v2) ← go b; return (c1 + c2, List.zipWith (· + ·) v1 v2)
  if let some (a, b) := bin? ``HSub.hSub ``Sub.sub ``Int.sub then
    let (c1, v1) ← go a; let (c2, v2) ← go b; return (c1 - c2, List.zipWith (· - ·) v1 v2)
  if let some (a, b) := bin? ``HMul.hMul ``Mul.mul ``Int.mul then
    let (c1, v1) ← go a; let (c2, v2) ← go b
    if v1.all (· == 0) then return (c1 * c2, v2.map (c1 * ·))
    if v2.all (· == 0) then return (c1 * c2, v1.map (· * c2))
    throwError "affine_safe: nonlinear multiplication `{e}`"
  throwError "affine_safe: unsupported affine expression `{e}`"

/-- Step 5a parser: unfolds predicate definitions and converts a bad-state formula `B`
    into DNF clause pairs `(E, D)` of homogeneous rows `[c₀, c₁, …, cₙ]`, tracking unfolded names. -/
private partial def parseBadDNF (st : Name) (fs : Array Name) (sv : Expr) (neg : Bool) (e : Expr) :
    MetaM (List (List (List ℚ) × List (List ℚ)) × List Name) := do
  let e := e.consumeMData.headBeta; let go := parseBadDNF st fs sv
  if e.isConstOf ``True then return (if neg then [] else [([], [])], [])
  if e.isConstOf ``False then return (if neg then [([], [])] else [], [])
  if e.isAppOfArity ``Not 1 then return ← go (!neg) e.appArg!
  if e.isArrow && e.bindingBody!.consumeMData.isConstOf ``False then return ← go (!neg) e.bindingDomain!
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
    let (c1, u1) ← go neg e.getAppArgs[0]!; let (c2, u2) ← go neg e.getAppArgs[1]!
    let cs := if (e.isAppOfArity ``Or 2) != neg then c1 ++ c2
              else c1.flatMap fun (e1, d1) => c2.map fun (e2, d2) => (e1 ++ e2, d1 ++ d2)
    return (cs, u1 ++ u2)
  if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then
    let (c1, v1) ← parseAffine st fs (some sv) e.getAppArgs[1]!
    let (c2, v2) ← parseAffine st fs (some sv) e.getAppArgs[2]!
    let row := (c1 - c2) :: List.zipWith (· - ·) v1 v2
    return (if (e.isAppOfArity ``Ne 3) != neg then [([], [row])] else [([row], [])], [])
  if let some e' ← unfoldDefinition? e then
    let (cs, us) ← go neg e'; return (cs, e.getAppFn.constName?.toList ++ us)
  throwError "affine_safe: unsupported bad-state formula `{e}`"

/-- Step 1 parser: traverses a conjunction of field updates `sPost.<field> = <affine(sPre)>`,
    recording each field's affine coefficient vector while rejecting duplicate assignments. -/
private partial def collectAssigns (st : Name) (fs : Array Name) (sPre sPost e : Expr)
    (acc : Array (Option (ℚ × List ℚ))) : MetaM (Array (Option (ℚ × List ℚ))) := do
  let e ← whnf e
  if e.isAppOfArity ``And 2 then
    collectAssigns st fs sPre sPost e.getAppArgs[1]!
      (← collectAssigns st fs sPre sPost e.getAppArgs[0]! acc)
  else if e.isAppOfArity ``Eq 3 then
    let some i := fieldIdx? st fs sPost e.getAppArgs[1]!
      | throwError "affine_safe: expected `s'.<attr>` on LHS, got `{e.getAppArgs[1]!}`"
    if acc[i]!.isSome then throwError "affine_safe: duplicate assignment to `{fs[i]!}`"
    return acc.set! i (some (← parseAffine st fs (some sPre) e.getAppArgs[2]!))
  else throwError "affine_safe: expected field assignment `s'.<attr> = <expr>`, got `{e}`"

/-- Unfolds an LTS definition down to `Cslib.LTS.mk <StepRel>`, returning the step relation and unfolded names. -/
private partial def extractStep (e : Expr) (acc : List Name := []) : MetaM (Expr × List Name) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Cslib.LTS.mk 3 then return (e.getAppArgs[2]!, acc)
  let some e' ← unfoldDefinition? e | throwError "affine_safe: LTS must be defined as `⟨ <StepRel> ⟩`"
  extractStep e' (e.getAppFn.constName?.toList ++ acc)

/-- Renders the integer invariant matrix `basis` as a Lean predicate `fun s : S => eq₁ ∧ … ∧ eq_q`. -/
private def mkInvTerm (st : Name) (fs : Array Name) (basis : List (List ℤ)) : MetaM (TSyntax `term) := do
  let sId := mkIdent `s; let lit (n : ℕ) := Syntax.mkNumLit (toString n)
  let eqs ← basis.mapM fun row => do
    let c0 := row.headD 0
    let mut acc? : Option (TSyntax `term) := none
    if c0 != 0 then acc? := some (← if c0 < 0 then `(-($(lit c0.natAbs) : ℤ)) else `(($(lit c0.natAbs) : ℤ)))
    for (w, i) in row.tail.zipIdx do
      if w == 0 then continue
      let p ← `($(mkCIdent (st ++ fs[i]!)) $sId)
      let t ← if w.natAbs == 1 then pure p else `($(lit w.natAbs) * $p)
      acc? := some (← match acc? with
        | none => if w > 0 then pure t else `(-$t)
        | some a => if w > 0 then `($a + $t) else `($a - $t))
    `($(acc?.getD (← `((0 : ℤ)))) = 0)
  let body ← match eqs.reverse with
    | [] => `(True) | last :: rest => rest.foldlM (fun acc e => `($e ∧ $acc)) last
  `(fun ($sId : $(mkCIdent st)) => $body)

/-- Step 5b (Kernel Certification):
    Splits `Or`/`And` hypotheses into individual DNF clauses, then discharges each clause
    via `contradiction`/`linarith` (Test 1) or by applying a `≠` hypothesis and proving its equality (Test 2). -/
private partial def dischargeBad : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if let some fvar ← withMainContext do
    (← getLCtx).findDeclM? fun d => do
      let ty := d.type.consumeMData
      return if !d.isImplementationDetail && (ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``And 2)
        then some d.fvarId else none then
    let goals ← withMainContext do (← getMainGoal).cases fvar
    setGoals (goals.map (·.mvarId)).toList; allGoals dischargeBad; return
  try evalTactic (← `(tactic| first | contradiction | linarith))
  catch _ =>
    let nes ← withMainContext do
      return (← getLCtx).foldl (init := #[]) fun out d =>
        let ty := d.type.consumeMData
        if !d.isImplementationDetail && (ty.isAppOfArity ``Ne 3 ||
            (ty.isAppOfArity ``Not 1 && ty.appArg!.consumeMData.isAppOfArity ``Eq 3))
        then out.push d.fvarId else out
    for fvar in nes do
      let saved ← saveState
      try
        let [g] ← withMainContext do (← getMainGoal).apply (mkFVar fvar) | restoreState saved; continue
        setGoals [g]; evalTactic (← `(tactic| linarith)); return
      catch _ => restoreState saved
    throwError "affine_safe: kernel certification failed for Step 5 clause"

/-- Main tactic driver executing Steps 1–5:
    1. Extracts initial vector `s0` and transition matrices `Ts`.
    2. Computes the rational affine hull `G` via fixed-point RREF.
    3. Extracts rational nullspace `W`, scales to `ℤ` for `φ_M`, and logs `φ_M` to InfoView.
    4. Applies `lts_safe` and certifies initiation (`norm_num`) and consecution (`linarith`).
    5. Refutes every bad-state DNF clause `(E, D)` via `step5Check` over `ℚ`, then certifies in Lean's kernel. -/
elab "affine_safe" : tactic => do
  -- Introduce any leading universal quantifiers / hypotheses
  repeat
    if !(← getMainTarget).isForall then break
    let hName ← withMainContext do return (← getLCtx).getUnusedName `h
    evalTactic (← `(tactic| intro $(mkIdent hName):ident))

  let (hDecl, st, fs, sExpr, W, invTerm, basisEmpty, initIds, stepIds) ← withMainContext do
    -- Locate the `Cslib.LTS.CanReach` reachability hypothesis
    let some (hDecl, stArg, mvArg, ltsExpr, initExpr, sExpr) ← (← getLCtx).findDeclM? fun d => do
      let ty := d.type.consumeMData
      if !d.isImplementationDetail && ty.isAppOfArity ``Cslib.LTS.CanReach 5 then
        let a := ty.getAppArgs; return some (d, a[0]!, a[1]!, a[2]!, a[3]!, a[4]!.consumeMData)
      return none
      | throwError "affine_safe: no `Cslib.LTS.CanReach` hypothesis found"

    let .const st _ := (← whnf stArg).getAppFn
      | throwError "affine_safe: state type must be a non-parametric structure"
    let fs := getStructureFields (← getEnv) st; let n := fs.size
    if n == 0 then throwError "affine_safe: state structure must have at least one field"
    let .const mvName lvls := (← whnf mvArg).getAppFn
      | throwError "affine_safe: action type must be an inductive enum"
    let indVal ← getConstInfoInduct mvName
    let (stepExpr, ltsUnfolds) ← extractStep ltsExpr

    -- Step 1: Parse `initExpr` into `s0` and lift each transition arm into an `(n+1)×(n+1)` matrix `T_a`
    let initVal ← whnf initExpr
    unless initVal.getAppNumArgs == n do
      throwError "affine_safe: could not extract `{n}` fields from `{initExpr}`"
    let s0 ← initVal.getAppArgs.toList.mapM fun arg => return (← parseAffine st fs none arg).1
    let Ts ← withLocalDeclD `sPre stArg fun sPre => withLocalDeclD `sPost stArg fun sPost =>
      indVal.ctors.mapM fun ctor => do
        let assigned ← collectAssigns st fs sPre sPost
          (mkApp3 stepExpr sPre (mkConst ctor lvls) sPost) (List.replicate n none).toArray
        let rows ← assigned.toList.zipIdx.mapM fun (v?, i) => match v? with
          | some aff => return aff
          | none => throwError "affine_safe: missing assignment to `{fs[i]!}` in `{ctor}`"
        return ((1 : ℚ) :: rows.map (·.1)) ::
          (List.range n).map fun j => (0 : ℚ) :: rows.map fun (_, a) => a.getD j 0

    -- Steps 2 & 3: Compute rational nullspace `W`, scale to `ℤ`, and construct Lean invariant syntax
    let W := kernelBasisQ n (affineHull n s0 Ts)
    let basisZ := scaleToInt W
    let invTerm ← mkInvTerm st fs basisZ
    let initIds := (initExpr.getAppFn.constName?.toList.toArray ++ fs.map (st ++ ·)).map mkCIdent
    let stepIds := (#[``Cslib.LTS.Tr] ++ ltsUnfolds.reverse.toArray ++
      stepExpr.getAppFn.constName?.toList.toArray).map mkCIdent
    return (hDecl, st, fs, sExpr, W, invTerm, basisZ.isEmpty, initIds, stepIds)

  -- Print the synthesized invariant in the Lean InfoView
  withMainContext do logInfo m!"affine_safe: invariant := {← elabTerm invTerm none}"

  -- Step 4: Apply `lts_safe` to generate three subgoals (initiation, consecution, safety)
  let clearH : TacticM Unit := try setGoals [← (← getMainGoal).clear hDecl.fvarId] catch _ => pure ()
  evalTactic (← `(tactic| refine $(mkCIdent ``lts_safe) $invTerm $(mkIdent hDecl.userName) ?_ ?_ ?_))

  -- Subgoal 1 (Initiation): verify `inv init`
  focus do
    clearH
    if basisEmpty then evalTactic (← `(tactic| exact True.intro))
    else
      evalTactic (← `(tactic| try dsimp only [$[$initIds:ident],*]))
      evalTactic (← `(tactic| repeat' apply And.intro))
      allGoals (evalTactic (← `(tactic| norm_num)))

  -- Subgoal 2 (Consecution): verify `∀ u m v, inv u → lts.Tr u m v → inv v`
  focus do
    clearH
    if basisEmpty then
      evalTactic (← `(tactic| intro _ _ _ _ _))
      evalTactic (← `(tactic| exact True.intro))
    else
      let (mId, htrId) ← withMainContext do
        let lctx ← getLCtx; return (mkIdent (lctx.getUnusedName `m), mkIdent (lctx.getUnusedName `htr))
      evalTactic (← `(tactic| intro _ $mId:ident _ _ $htrId:ident))
      evalTactic (← `(tactic| cases $mId:ident))
      allGoals do
        evalTactic (← `(tactic| try dsimp only [$[$stepIds:ident],*] at $htrId:ident))
        evalTactic (← `(tactic| repeat' apply And.intro))
        allGoals (evalTactic (← `(tactic| linarith)))

  -- Subgoal 3 (Safety): verify `inv s → P` via Step 5a rank check and Step 5b kernel certification
  focus do
    clearH
    let hbadId ← withMainContext do return mkIdent ((← getLCtx).getUnusedName `hbad)
    evalTactic (← `(tactic| intro _))
    let gTy ← withMainContext do return (← getMainTarget).consumeMData
    if !(gTy.isAppOfArity ``Not 1 || gTy.isAppOfArity ``Ne 3 ||
        (gTy.isArrow && gTy.bindingBody!.consumeMData.isConstOf ``False)) then
      evalTactic (← `(tactic| apply Classical.byContradiction))
    evalTactic (← `(tactic| intro $hbadId:ident))
    -- Step 5a: Pure-matrix ℚ decision check on `W` and DNF clauses `(E, D)`
    let badUnfolds ← withMainContext do
      let some badDecl := (← getLCtx).findFromUserName? hbadId.getId
        | throwError "affine_safe: failed to locate bad-state hypothesis"
      let (clauses, unfolds) ← parseBadDNF st fs sExpr false badDecl.type
      unless step5Check fs.size W clauses do
        throwError "affine_safe: UNKNOWN (bad-state clause not ruled out by rational affine hull)"
      return unfolds.eraseDups.toArray.map mkCIdent
    -- Step 5b: Unfold bad-state definitions, push negations to atoms, and certify in Lean's kernel
    if !badUnfolds.isEmpty then
      evalTactic (← `(tactic| try dsimp only [$[$badUnfolds:ident],*] at $hbadId:ident))
    let simpIds := #[``affine_safe_not_and_or, ``not_or, ``ne_eq,
      ``Classical.not_not, ``not_true_eq_false, ``not_false_eq_true].map mkCIdent
    evalTactic (← `(tactic| try simp only [$[$simpIds:ident],*] at $hbadId:ident))
    dischargeBad
