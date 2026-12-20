import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace Macaulay

open scoped Classical

variable {ι τ : Type} [Fintype ι]

/-- Exponent vectors through the first degree forcing a fifth power. -/
def Idx (ι : Type) [Fintype ι] :=
  {a : ι → ℕ // ∑ k, a k ≤ 4 * Fintype.card ι + 1}

instance : DecidableEq (Idx ι) := Classical.typeDecidableEq _

private def boundMap (ι : Type) [Fintype ι] :
    Idx ι ↪ (ι → Fin (4 * Fintype.card ι + 2)) where
  toFun a k := ⟨a.val k, Nat.lt_succ_of_le (le_trans
    (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    a.property)⟩
  inj' := by
    intro a b h
    exact Subtype.ext (funext fun k => congrArg Fin.val (congrFun h k))

instance : Fintype (Idx ι) := Fintype.ofInjective (boundMap ι) (boundMap ι).injective

theorem card_idx_le (ι : Type) [Fintype ι] :
    Fintype.card (Idx ι) ≤ (4 * Fintype.card ι + 2) ^ Fintype.card ι := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_embedding (boundMap ι)

private def mono (x : ι → ℝ) (a : ι → ℕ) := ∏ i, x i ^ a i

private theorem mono_add (x : ι → ℝ) (a b : ι → ℕ) :
    mono x (a + b) = mono x a * mono x b := by
  simp only [mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem mono_single [DecidableEq ι] (x : ι → ℝ) (i : ι) (n : ℕ) :
    mono x (Pi.single i n) = x i ^ n := by
  simp [mono, Pi.single_apply]

private def valVec (x : ι → ℝ) (a : Idx ι) := mono x a.val

private theorem valVec_ne (x : ι → ℝ) : valVec x ≠ 0 := by
  let z : Idx ι := ⟨fun _ => 0, by simp⟩
  intro h
  have hz := congrFun h z
  simp [valVec, mono, z] at hz

private def dot (r : Idx ι → ℤ) (v : Idx ι → ℝ) := ∑ b, (r b : ℝ) * v b

private def unitRow (a : Idx ι) (b : Idx ι) : ℤ := if a = b then 1 else 0

private theorem unitBound (a b : Idx ι) : (unitRow a b).natAbs ≤ 1 := by
  unfold unitRow
  split <;> simp

@[simp] private theorem dot_unitRow (a : Idx ι) (v : Idx ι → ℝ) :
    dot (unitRow a) v = v a := by
  simp [dot, unitRow]

@[simp] private theorem dot_neg (a : Idx ι → ℤ) (v : Idx ι → ℝ) :
    dot (-a) v = -dot a v := by
  simp [dot, Finset.sum_neg_distrib]

@[simp] private theorem dot_zero (v : Idx ι → ℝ) : dot 0 v = 0 := by
  simp [dot]

private def terms (s : Finset τ) (c : τ → ℤ) (a : τ → Idx ι) (b : Idx ι) :=
  ∑ u ∈ s, c u * unitRow (a u) b

private theorem termsBound (s : Finset τ) (c : τ → ℤ) (a : τ → Idx ι) (b : Idx ι) :
    (terms s c a b).natAbs ≤ ∑ u ∈ s, (c u).natAbs := by
  have h : |terms s c a b| ≤ ∑ u ∈ s, |c u| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro u _
    unfold unitRow
    split <;> simp
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_sum, Int.natCast_natAbs] using h

private theorem dot_terms (s : Finset τ) (c : τ → ℤ) (a : τ → Idx ι) (v : Idx ι → ℝ) :
    dot (terms s c a) v = ∑ u ∈ s, (c u : ℝ) * v (a u) := by
  simp only [dot, terms, Int.cast_sum, Finset.sum_mul, Int.cast_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u _ => congrArg ((c u : ℝ) * ·) (dot_unitRow (a u) v))

private def degree (a : Idx ι) := ∑ k, a.val k

private theorem big_index (a : Idx ι) (ha : 4 * Fintype.card ι < degree a) :
    ∃ i, 5 ≤ a.val i := by
  by_contra h
  have aux : ∑ i, a.val i ≤ ∑ _i : ι, (4 : ℕ) := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.le_of_lt_succ (lt_of_not_ge (fun hi => h ⟨i,hi⟩))
  apply ha.not_ge
  simpa [degree, mul_comm] using aux

private theorem row_exists {K : ℕ} (x : ι → ℝ) (t : ℝ) (s : ι → Finset τ)
    (coeff : ι → τ → ℤ) (expo : ι → τ → ι → ℕ) (j : ι) (hK : 1 ≤ K)
    (hdeg : ∀ i u, u ∈ s i → ∑ k, expo i u k ≤ 3)
    (hsize : ∀ i, ∑ u ∈ s i, (coeff i u).natAbs ≤ K)
    (heq : ∀ i, (x i)^5 + t * (∑ u ∈ s i, (coeff i u : ℝ) * ∏ k, (x k) ^ (expo i u k)) = 0)
    (a : Idx ι) :
    ∃ A B C : Idx ι → ℤ,
      (∀ b, (A b).natAbs ≤ K) ∧ (∀ b, (B b).natAbs ≤ K) ∧ (∀ b, (C b).natAbs ≤ K) ∧
      (∀ v : Idx ι → ℝ, dot A v + dot C v = 0 →
        (∀ b, degree a < degree b → v b = 0) → v a = 0) ∧
      dot A (valVec x) + t * dot B (valVec x) + x j * dot C (valVec x) = 0 := by
  by_cases ha : degree a ≤ 4 * Fintype.card ι
  · have he : ∑ i, (a.val + Pi.single j 1 : ι → ℕ) i = degree a + 1 := by
      simp [degree, Pi.single_apply, Finset.sum_add_distrib]
    let b : Idx ι := ⟨a.val + Pi.single j 1, he.le.trans (Nat.succ_le_succ ha)⟩
    refine ⟨-unitRow b, 0, unitRow a, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      simpa using (unitBound b l).trans hK
    · simp
    · exact fun l => (unitBound a l).trans hK
    · intro v hv hi
      have hb : degree a < degree b := he.ge
      simpa [hi b hb] using hv
    · have hv : valVec x b = valVec x a * x j := by
        change mono x (a.val + Pi.single j 1) = mono x a.val * x j
        rw [mono_add, mono_single, pow_one]
      simp [hv, mul_comm]
  · obtain ⟨i, hi⟩ := big_index a (lt_of_not_ge ha)
    let r := a.val - Pi.single i 5
    have hr : r + Pi.single i 5 = a.val := by
      funext l
      change a.val l - (Pi.single i 5 : ι → ℕ) l + (Pi.single i 5 : ι → ℕ) l = a.val l
      apply Nat.sub_add_cancel
      by_cases h : l = i
      · subst l
        simpa using hi
      · simp [h]
    have hd : (∑ k, r k) + 5 ≤ 4 * Fintype.card ι + 1 := by
      have e : ∑ k, (r + Pi.single i 5 : ι → ℕ) k ≤ 4 * Fintype.card ι + 1 := by
        rw [hr]
        exact a.property
      simpa [Pi.single_apply, Finset.sum_add_distrib] using e
    have legal (u : τ) (hu : u ∈ s i) :
        ∑ k, (r + expo i u) k ≤ 4 * Fintype.card ι + 1 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact (Nat.add_le_add_left ((hdeg i u hu).trans (by decide : 3 ≤ 5)) _).trans hd
    let idx : τ → Idx ι := fun u => if hu : u ∈ s i then ⟨r + expo i u, legal u hu⟩ else a
    refine ⟨unitRow a, terms (s i) (coeff i) idx, 0, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun b => (unitBound a b).trans hK
    · exact fun b => (termsBound (s i) (coeff i) idx b).trans (hsize i)
    · simp
    · intro v hv _
      simpa using hv
    · have hv : valVec x a = mono x r * (x i)^5 := by
        change mono x a.val = _
        rw [← hr, mono_add, mono_single]
      have hv' : dot (terms (s i) (coeff i) idx) (valVec x) =
          mono x r * ∑ u ∈ s i, (coeff i u : ℝ) * ∏ k, (x k) ^ (expo i u k) := by
        rw [dot_terms, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have e : valVec x (idx u) = mono x r * mono x (expo i u) := by
          unfold idx
          erw [dite_eq_left hu]
          exact mono_add x r (expo i u)
        rw [e, mul_left_comm]
        rfl
      rw [dot_unitRow, hv, hv', dot_zero, mul_zero, add_zero, mul_left_comm t, ← mul_add,
        heq i, mul_zero]

private theorem eval_mulVec (A B C : Matrix (Idx ι) (Idx ι) ℤ) (t X : ℝ)
    (v : Idx ι → ℝ) (a : Idx ι) :
    (Matrix.of fun a b => (A a b : ℝ) + t * B a b + X * C a b).mulVec v a =
    dot (A a) v + t * dot (B a) v + X * dot (C a) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, dot, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

private theorem kernel_zero (v : Idx ι → ℝ)
    (h : ∀ a, (∀ b, degree a < degree b → v b = 0) → v a = 0) : v = 0 := by
  suffices hb : ∀ n : ℕ, ∀ a, 4 * Fintype.card ι + 1 ≤ degree a + n → v a = 0 by
    funext a
    exact hb (4 * Fintype.card ι + 1) a (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    intro a ha
    apply h
    intro b hb
    have hle : degree b ≤ 4 * Fintype.card ι + 1 := b.property
    omega
  | succ n ih =>
    intro a ha
    apply h
    intro b hb
    exact ih b (by omega)

/-- A matrix pencil singular at the specified coordinate but nonsingular at (0,1). -/
theorem certificate {K : ℕ} (x : ι → ℝ) (t : ℝ) (s : ι → Finset τ)
    (coeff : ι → τ → ℤ) (expo : ι → τ → ι → ℕ) (j : ι) (hK : 1 ≤ K)
    (hdeg : ∀ i u, u ∈ s i → ∑ k, expo i u k ≤ 3)
    (hsize : ∀ i, ∑ u ∈ s i, (coeff i u).natAbs ≤ K)
    (heq : ∀ i, (x i)^5 + t * (∑ u ∈ s i, (coeff i u : ℝ) * ∏ k, (x k) ^ (expo i u k)) = 0) :
    ∃ A B C : Matrix (Idx ι) (Idx ι) ℤ,
      (∀ a b, (A a b).natAbs ≤ K) ∧ (∀ a b, (B a b).natAbs ≤ K) ∧
      (∀ a b, (C a b).natAbs ≤ K) ∧
      (Matrix.of fun a b => (A a b : ℝ) + (0:ℝ) * B a b + (1:ℝ) * C a b).det ≠ 0 ∧
      (Matrix.of fun a b => (A a b : ℝ) + t * B a b + x j * C a b).det = 0 := by
  choose A B C hA hB hC hind hvec using row_exists x t s coeff expo j hK hdeg hsize heq
  let A' := Matrix.of A
  let B' := Matrix.of B
  let C' := Matrix.of C
  refine ⟨A', B', C', hA, hB, hC, ?_, ?_⟩
  · rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    apply sub_eq_zero.mp
    apply kernel_zero
    intro a
    apply hind a (v - w)
    have h := congrFun (sub_eq_zero.mpr hvw) a
    rw [← Matrix.mulVec_sub, eval_mulVec, zero_mul, add_zero, one_mul] at h
    exact h
  · by_contra hn
    have hunit := isUnit_iff_ne_zero.mpr hn
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit] at hunit
    apply valVec_ne x
    apply hunit
    funext a
    rw [Matrix.mulVec_zero, eval_mulVec]
    exact hvec a

end Macaulay
