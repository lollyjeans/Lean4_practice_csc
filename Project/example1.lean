import AffineSafe

structure Company where
    bench : ℤ
    client_delivery : ℤ
    RnD: ℤ

inductive Move
    | forward_deploy -- bench -> client_delivery
    | secondment -- client delivery -> RnD
    | wrap_up -- RnD -> bench

def base_step : Company → Move → Company → Prop
    | s, .forward_deploy, s' =>
        s'.bench = s.bench - 1
        ∧ s'.client_delivery = s.client_delivery + 1
        ∧ s'.RnD = s.RnD
    | s, .secondment, s' =>
        s'.bench = s.bench
        ∧ s'.client_delivery = s.client_delivery - 1
        ∧ s'.RnD = s.RnD + 1
    | s, .wrap_up, s' =>
        s'.bench = s.bench + 1
        ∧ s'.client_delivery = s.client_delivery
        ∧ s'.RnD = s.RnD - 1

def CompanyLTS : Cslib.LTS Company Move := ⟨ base_step ⟩

def init_state : Company := { bench := 120, client_delivery := 0, RnD := 0 }

def bad_state (s : Company) : Prop := s.bench + s.client_delivery + s.RnD ≠ 120

theorem system_is_safe_manual (s : Company) : CompanyLTS.CanReach init_state s → ¬bad_state s := by (
    let inv_formula (s : Company) : Prop := s.bench + s.client_delivery + s.RnD = 120
    have invariant_formula_implies_safety : ∀ s, inv_formula s → ¬bad_state s := by (
        intro s h_inv h_bad
        exact h_bad h_inv
    )
    intro h_reach
    apply invariant_formula_implies_safety s

    have step_preserves_inv : ∀ s1 s2 m, base_step s1 m s2 → inv_formula s1 → inv_formula s2 := by (
        intro s1 s2 m h_trans h_inv_s1
        cases m <;> (
            simp only [inv_formula, base_step] at *
            linarith
        )
    )

    have reach_length_induction : ∀ {s_start s_end : Company}, CompanyLTS.CanReach s_start s_end → (inv_formula s_start → inv_formula s_end) := by (
        intro s_start s_end h
        rcases h with ⟨trace, h_mtr⟩
        induction h_mtr
        · {
            intro h_inv_s
            exact h_inv_s
        }
        · {
            intro h_inv_start
            solve_by_elim [step_preserves_inv]
        }
    )
    apply reach_length_induction h_reach
    simp only [inv_formula, init_state]
    bv_decide
)


theorem system_is_safe (s : Company) : CompanyLTS.CanReach init_state s → ¬bad_state s := by (
    affine_safe
)
