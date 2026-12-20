import Size
import Macaulay

namespace GridDominance

theorem bounded_system {ι τ : Type} [Fintype ι] (N : ℕ) (hN : 10 ≤ N)
    (hm : Fintype.card ι ≤ N^3)
    (s : ι → Finset τ) (coeff : ι → τ → ℤ) (expo : ι → τ → ι → ℕ)
    (hdeg : ∀ i u, u ∈ s i → ∑ k, expo i u k ≤ 3)
    (hsize : ∀ i, ∑ u ∈ s i, (coeff i u).natAbs ≤ N^6)
    (W : ℝ) (P : (ι → ℝ) → Prop)
    (hs : ∀ t : ℝ, W < t → ∃ x : ι → ℝ, (∀ i, |x i| ≤ W) ∧ P x ∧
      ∀ i, (x i)^5 + t * (∑ u ∈ s i, (coeff i u : ℝ) * ∏ k, (x k) ^ (expo i u k)) = 0) :
    ∃ x : ι → ℝ, P x ∧ ∀ i, |x i| ≤ ((2^(2^(N^8)) : ℕ) : ℝ) := by
  classical
  let M := Fintype.card (Macaulay.Idx ι)
  let H := 2 * (size M (N^6) : ℝ) * W^M
  obtain ⟨t,ht⟩ := exists_gt (max W H)
  obtain ⟨x,hx,hp,heq⟩ := hs t ((le_max_left W H).trans_lt ht)
  have hK : 1 ≤ N^6 := one_le_pow₀ (by omega)
  refine ⟨x,hp,fun i => ?_⟩
  obtain ⟨A,B,C,ha,hb,hc,h1,h0⟩ :=
    Macaulay.certificate x t s coeff expo i hK hdeg hsize heq
  have hcard := card_estimate N (Fintype.card ι) M hN hm (Macaulay.card_idx_le ι)
  apply le_trans (matrix_bound A B C (N^6) hK ha hb hc t (x i) W (hx i)
    ((le_max_right W H).trans_lt ht) h1 h0)
  exact_mod_cast size_estimate N M hN hcard

end GridDominance
