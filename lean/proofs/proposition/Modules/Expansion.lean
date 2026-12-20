import Dominance
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

namespace GridDominance
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Terms (ι : Type) := Equiv.Perm ι × (ι → Fin 3)

def choice (a b c : ℤ) (r : Fin 3) : ℤ :=
  if r = 0 then a else if r = 1 then b else c

def wt (r u : Fin 3) : ℕ := if r = u then 1 else 0

def power (r : Fin 3) (u : Terms ι) := ∑ i, wt r (u.2 i)

def cf (A B C : Matrix ι ι ℤ) (u : Terms ι) : ℤ :=
  (Equiv.Perm.sign u.1 : ℤ) * ∏ i, choice (A (u.1 i) i) (B (u.1 i) i) (C (u.1 i) i) (u.2 i)

lemma expand_entry (a b c : ℤ) (t x : ℝ) :
    (a : ℝ) + t*b + x*c =
    ∑ r : Fin 3, (choice a b c r : ℝ) * (t^wt 1 r*x^wt 2 r) := by
  simp [Fin.sum_univ_succ, choice, wt]
  ring

lemma expansion (A B C : Matrix ι ι ℤ) (t x : ℝ) :
    (Matrix.of fun i j => (A i j : ℝ) + t * B i j + x * C i j).det =
      ∑ u : Terms ι, (cf A B C u : ℝ) * (t^power 1 u*x^power 2 u) := by
  rw [Matrix.det_apply', Fintype.sum_prod_type]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, expand_entry, Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [cf, power, Int.cast_mul, Int.cast_prod, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

omit [DecidableEq ι] in
lemma power_le (r : Fin 3) (u : Terms ι) : power r u ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ _i : ι, (1 : ℕ) := by
      unfold power
      exact sum_le_sum (fun i _ => by unfold wt; split <;> simp)
    _ = _ := by simp

omit [DecidableEq ι] [Fintype ι] in
lemma abs_product (s : Finset ι) (f : ι → ℤ) (K : ℕ)
    (h : ∀ i, (f i).natAbs ≤ K) : (∏ i ∈ s, f i).natAbs ≤ K^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hn ih =>
    rw [prod_insert hn, Int.natAbs_mul, card_insert_of_notMem hn, pow_succ']
    exact Nat.mul_le_mul (h a) ih

lemma cf_le (A B C : Matrix ι ι ℤ) (K : ℕ)
    (ha : ∀ i j, (A i j).natAbs ≤ K)
    (hb : ∀ i j, (B i j).natAbs ≤ K)
    (hc : ∀ i j, (C i j).natAbs ≤ K) (u : Terms ι) :
    (cf A B C u).natAbs ≤ K ^ Fintype.card ι := by
  have hu (i : ι) :
      (choice (A (u.1 i) i) (B (u.1 i) i) (C (u.1 i) i) (u.2 i)).natAbs ≤ K := by
    unfold choice
    split
    · apply ha
    split
    · apply hb
    · apply hc
  have he : (Equiv.Perm.sign u.1 : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign u.1) with h|h <;> simp [h]
  rw [cf, Int.natAbs_mul, he, one_mul, ← Finset.card_univ]
  exact abs_product _ _ K hu

def size (M K : ℕ) := M.factorial * 3^M * K^M

lemma weight_bound (A B C : Matrix ι ι ℤ) (K : ℕ)
    (ha : ∀ i j, (A i j).natAbs ≤ K)
    (hb : ∀ i j, (B i j).natAbs ≤ K)
    (hc : ∀ i j, (C i j).natAbs ≤ K) :
    ∑ u : Terms ι, |(cf A B C u : ℝ)| ≤ (size (Fintype.card ι) K : ℝ) := by
  calc
    _ ≤ ∑ _u : Terms ι, ((K ^ Fintype.card ι : ℕ) : ℝ) := by
      refine sum_le_sum fun u _ => ?_
      have h := cf_le A B C K ha hb hc u
      simpa using (Nat.cast_le.mpr h : ((cf A B C u).natAbs : ℝ) ≤ _)
    _ = _ := by
      simp [size, Terms, Fintype.card_prod, Fintype.card_perm,
        nsmul_eq_mul]

lemma matrix_bound (A B C : Matrix ι ι ℤ) (K : ℕ) (hk : 1 ≤ K)
    (ha : ∀ i j, (A i j).natAbs ≤ K)
    (hb : ∀ i j, (B i j).natAbs ≤ K)
    (hc : ∀ i j, (C i j).natAbs ≤ K)
    (t x W : ℝ) (hw : |x| ≤ W)
    (ht : 2 * (size (Fintype.card ι) K : ℝ) * W ^ Fintype.card ι < t)
    (h1 : (Matrix.of fun i j => (A i j : ℝ) + (0:ℝ)*B i j + (1:ℝ)*C i j).det ≠ 0)
    (h0 : (Matrix.of fun i j => (A i j : ℝ) + t*B i j + x*C i j).det = 0) :
    |x| ≤ 2 * (size (Fintype.card ι) K : ℝ) := by
  rw [expansion] at h1 h0
  have hd : 1 ≤ (size (Fintype.card ι) K : ℝ) := by
    have hpos : 0 < size (Fintype.card ι) K := by
      unfold size
      have := Nat.factorial_pos (Fintype.card ι)
      positivity
    exact_mod_cast hpos
  by_contra! hx
  exact no_zero (cf A B C) (power 1) (power 2) (power_le 2) hd hx hw ht univ
    (weight_bound A B C K ha hb hc) h1 h0

end GridDominance
