import Coordinate
import Optimization
import Transport

theorem uniform_grid_bound75 {n : ℕ} (_hn : 3 ≤ n) (p : Fin n → Pt75)
    (hp : general75 p) : Bound75 n p := by
  classical
  have hm : Fintype.card (GridOpt.Var n) ≤ (n+10)^3 := by
    simp only [GridOpt.Var, GridOpt.Tri, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (n*n)]
  obtain ⟨W,τ,s,c,e,hd,hc,ho⟩ := GridOpt.optimize p hp
  let P := fun x : GridOpt.Var n → ℝ =>
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (1:ℝ)/2 ≤ (GridOpt.sign p i j k : ℝ) *
        turn75 (GridOpt.pt x i) (GridOpt.pt x j) (GridOpt.pt x k)
  obtain ⟨x,hx,hw⟩ := GridDominance.bounded_system (n+10) (by omega) hm s c e hd hc W P ho
  refine ⟨GridOpt.pt x,fun i => ⟨hw (.inl (i,false)),hw (.inl (i,true))⟩,?_⟩
  intro i j k hij hik hjk hpos
  simpa only [GridOpt.sign,ite_eq_left hpos,Int.cast_one,one_mul] using hx i j k hij hik hjk
