import AffineSafe

/-!
NOTE: the following code was written by AI
-/

structure StringState where
    f1 : ℤ  -- fundamental frequency (Hz)
    f2 : ℤ  -- 2nd harmonic / octave (Hz)
    f3 : ℤ  -- 3rd harmonic / octave + fifth (Hz)

inductive StringMove
    | tuneUp
    | tuneDown
    | octaveHarmonic
    | fifthHarmonic

def stringStep : StringState → StringMove → StringState → Prop
    | s, .tuneUp, s' =>
        s'.f1 = s.f1 + 1 ∧ s'.f2 = s.f2 + 2 ∧ s'.f3 = s.f3 + 3
    | s, .tuneDown, s' =>
        s'.f1 = s.f1 - 1 ∧ s'.f2 = s.f2 - 2 ∧ s'.f3 = s.f3 - 3
    |s, .octaveHarmonic, s' =>
        s'.f1 = 2 * s.f1 ∧ s'.f2 = 2 * s.f2 ∧ s'.f3 = 2 * s.f3
    |s, .fifthHarmonic, s' =>
        s'.f1 = 3 * s.f1 ∧ s'.f2 = 3 * s.f2 ∧ s'.f3 = 3 * s.f3

def stringLTS : Cslib.LTS StringState StringMove := ⟨stringStep⟩

-- Open A string on a guitar / A2 string course on a piano (110 Hz, 220 Hz, 330 Hz)
def stringInit : StringState := ⟨110, 220, 330⟩

-- Bad states:
--   Clause 1: the 3:2 acoustic fifth between f2 and f3 drifts by 10 Hz
--   Clause 2: concert pitch A4 (440 Hz) fails to produce an 880 Hz 2nd harmonic
def HarmonicViolation (s : StringState) : Prop := (3 * s.f2 - 2 * s.f3 = 10) ∨ (s.f1 = 440 ∧ s.f2 ≠ 880)

theorem string_harmonics_safe (s : StringState) : stringLTS.CanReach stringInit s → ¬HarmonicViolation s := by (
    affine_safe
)
