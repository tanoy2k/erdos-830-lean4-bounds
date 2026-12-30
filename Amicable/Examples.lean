/-
Exact divisor sums and amicability of five classical pairs, via prime-power
factorizations and multiplicativity (no expansion of large divisor sets).
-/
import Amicable.Generation
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

namespace Amicable

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem sigma_4 : σ 1 4 = 7 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, sigma_one_apply_prime_pow Nat.prime_two]
  simp [Finset.sum_range_succ]

theorem sigma_16 : σ 1 16 = 31 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, sigma_one_apply_prime_pow Nat.prime_two]
  simp [Finset.sum_range_succ]

theorem sigma_32 : σ 1 32 = 63 := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, sigma_one_apply_prime_pow Nat.prime_two]
  simp [Finset.sum_range_succ]

theorem sigma_121 : σ 1 121 = 133 := by
  rw [show (121 : ℕ) = 11 ^ 2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]
  simp [Finset.sum_range_succ]

/-- `σ(A p q)` for concrete data, all side conditions by `norm_num`. -/
theorem sigma_apq {A p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hAp : A.Coprime p) (hAq : A.Coprime q) (hs : σ 1 A = s) :
    σ 1 (A * p * q) = s * ((p + 1) * (q + 1)) := by
  rw [sigma_mul_two_primes hp hq hpq hAp hAq, hs]

theorem sigma_ar {A r s : ℕ} (hr : r.Prime) (hAr : A.Coprime r) (hs : σ 1 A = s) :
    σ 1 (A * r) = s * (r + 1) := by
  rw [sigma_mul_prime hr hAr, hs]

-- 220 = 2^2·5·11, 284 = 2^2·71
theorem sigma_220 : σ 1 220 = 504 := by
  have h := sigma_apq (A := 4) (p := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sigma_4
  norm_num at h; exact h
theorem sigma_284 : σ 1 284 = 504 := by
  have h := sigma_ar (A := 4) (r := 71) (by norm_num) (by norm_num) sigma_4
  norm_num at h; exact h

-- 1184 = 2^5·37, 1210 = 11^2·2·5
theorem sigma_1184 : σ 1 1184 = 2394 := by
  have h := sigma_ar (A := 32) (r := 37) (by norm_num) (by norm_num) sigma_32
  norm_num at h; exact h
theorem sigma_1210 : σ 1 1210 = 2394 := by
  have h := sigma_apq (A := 121) (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sigma_121
  norm_num at h; exact h

-- 2620 = 2^2·5·131, 2924 = 2^2·17·43
theorem sigma_2620 : σ 1 2620 = 5544 := by
  have h := sigma_apq (A := 4) (p := 5) (q := 131) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sigma_4
  norm_num at h; exact h
theorem sigma_2924 : σ 1 2924 = 5544 := by
  have h := sigma_apq (A := 4) (p := 17) (q := 43) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sigma_4
  norm_num at h; exact h

-- 5020 = 2^2·5·251, 5564 = 2^2·13·107
theorem sigma_5020 : σ 1 5020 = 10584 := by
  have h := sigma_apq (A := 4) (p := 5) (q := 251) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sigma_4
  norm_num at h; exact h
theorem sigma_5564 : σ 1 5564 = 10584 := by
  have h := sigma_apq (A := 4) (p := 13) (q := 107) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sigma_4
  norm_num at h; exact h

-- 17296 = 2^4·23·47, 18416 = 2^4·1151
theorem sigma_17296 : σ 1 17296 = 35712 := by
  have h := sigma_apq (A := 16) (p := 23) (q := 47) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) sigma_16
  norm_num at h; exact h
theorem sigma_18416 : σ 1 18416 = 35712 := by
  have h := sigma_ar (A := 16) (r := 1151) (by norm_num) (by norm_num) sigma_16
  norm_num at h; exact h

theorem amicable_220_284 : IsAmicable 220 284 := ⟨by rw [sigma_220], by rw [sigma_284], by norm_num⟩
theorem amicable_1184_1210 : IsAmicable 1184 1210 :=
  ⟨by rw [sigma_1184], by rw [sigma_1210], by norm_num⟩
theorem amicable_2620_2924 : IsAmicable 2620 2924 :=
  ⟨by rw [sigma_2620], by rw [sigma_2924], by norm_num⟩
theorem amicable_5020_5564 : IsAmicable 5020 5564 :=
  ⟨by rw [sigma_5020], by rw [sigma_5564], by norm_num⟩
theorem amicable_17296_18416 : IsAmicable 17296 18416 :=
  ⟨by rw [sigma_17296], by rw [sigma_18416], by norm_num⟩

/-- Classical distinct-positive form of the five pairs. -/
theorem five_pairs_amicablePair :
    AmicablePair 220 284 ∧ AmicablePair 1184 1210 ∧ AmicablePair 2620 2924 ∧
    AmicablePair 5020 5564 ∧ AmicablePair 17296 18416 :=
  ⟨isAmicable_iff_amicablePair.1 amicable_220_284, isAmicable_iff_amicablePair.1 amicable_1184_1210,
   isAmicable_iff_amicablePair.1 amicable_2620_2924, isAmicable_iff_amicablePair.1 amicable_5020_5564,
   isAmicable_iff_amicablePair.1 amicable_17296_18416⟩

/-! ### Rule instances (independent second derivation via `thabit_rule`) -/

/-- Thabit `k = 2`: primes 5, 11, 71 give (220, 284). -/
theorem thabit_k2 : IsAmicable 220 284 := by
  have h := thabit_rule (k := 2) (p := 5) (q := 11) (r := 71) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- Thabit `k = 4`: primes 23, 47, 1151 give (17296, 18416). -/
theorem thabit_k4 : IsAmicable 17296 18416 := by
  have h := thabit_rule (k := 4) (p := 23) (q := 47) (r := 1151) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- Thabit `k = 7`: primes 191, 383, 73727 give (9363584, 9437056). -/
theorem thabit_k7 : IsAmicable 9363584 9437056 := by
  have h := thabit_rule (k := 7) (p := 191) (q := 383) (r := 73727) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

end Amicable
