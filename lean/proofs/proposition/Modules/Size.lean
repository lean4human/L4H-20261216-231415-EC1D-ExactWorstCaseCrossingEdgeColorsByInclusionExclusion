import Expansion

namespace GridDominance

lemma pow2_self (x : ℕ) : x ≤ 2^x := by
  suffices x < 2^x by exact this.le
  induction x with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

lemma card_estimate (N m M : ℕ) (hN : 10 ≤ N) (hm : m ≤ N^3)
    (hM : M ≤ (4*m+2)^m) : M ≤ 2^(N^7) := by
  have hpp : 1 ≤ N^3 := one_le_pow₀ (by omega)
  have hstep : 4*m+2 ≤ N^4 := by
    have he := Nat.mul_le_mul_left (N^3) hN
    rw [show (4:ℕ) = 3+1 by rfl, pow_succ]
    omega
  calc
    M ≤ (4*m+2)^m := hM
    _ ≤ (2^(N^4))^m := Nat.pow_le_pow_left (hstep.trans (pow2_self _)) _
    _ = 2^(N^4*m) := (pow_mul _ _ _).symm
    _ ≤ 2^(N^4*N^3) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hm)
    _ = _ := by rw [← pow_add]

lemma size_estimate (N M : ℕ) (hN : 10 ≤ N) (hM : M ≤ 2^(N^7)) :
    2 * size M (N^6) ≤ 2^(2^(N^8)) := by
  have hc : M.factorial ≤ M^M := Nat.factorial_le_pow M
  have ha : M * 3 * N^6 ≤ 2^(N^7+2+N^6) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hM (by decide)) (pow2_self _)
  have hd : size M (N^6) ≤ 2^((N^7+2+N^6)*M) := by
    unfold size
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ha M)
    rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  have hp : 1 ≤ N^7 := one_le_pow₀ (by omega)
  have h67 : N^6 ≤ N^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h8 : N^7 * 10 ≤ N^8 := by
    rw [show (8:ℕ) = 7+1 by rfl,pow_succ]
    exact Nat.mul_le_mul_left _ hN
  let L := N^7+2+N^6
  have hexp : L*M+1 ≤ 2^(N^8) := by
    calc
      L*M+1 ≤ L*2^(N^7)+2^(N^7) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hM) (one_le_pow₀ (by decide))
      _ = (L+1)*2^(N^7) := by ring
      _ ≤ 2^(L+1)*2^(N^7) := Nat.mul_le_mul_right _ (pow2_self _)
      _ = 2^(L+1+N^7) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  calc
    _ ≤ 2 * 2^(L*M) := Nat.mul_le_mul_left 2 hd
    _ = 2^(L*M+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

end GridDominance
