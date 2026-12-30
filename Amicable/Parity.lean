/-
Parity of the divisor sum and exclusion of a power-of-two amicable partner.
-/
import Amicable.Structure

namespace Amicable

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem geom_sum_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : p ^ n % 2 = 1 := Nat.odd_iff.1 (hp.pow)
    omega

/-- If `a` is odd and `σ(a)` is odd then `a` is a perfect square. -/
theorem isSquare_of_odd_of_sigma_odd {a : ℕ} (ha : Odd a) (hs : Odd (σ 1 a)) : IsSquare a := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  by_cases hpa : p ∈ a.primeFactors
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hpodd : Odd p := Odd.of_dvd_nat ha (Nat.dvd_of_mem_primeFactors hpa)
    have h2 : 2 ∣ ∑ i ∈ Finset.range (a.factorization p + 1), p ^ (i * 1) := by
      simp only [Nat.mul_one]
      have := geom_sum_mod_two hpodd (a.factorization p + 1)
      have := Nat.odd_iff.1 hodd
      omega
    have hdvd := Finset.dvd_prod_of_mem
      (fun q => ∑ i ∈ Finset.range (a.factorization q + 1), q ^ (i * 1)) hpa
    rw [← sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ha0] at hdvd
    have := dvd_trans h2 hdvd
    rw [← even_iff_two_dvd] at this
    exact (Nat.not_even_iff_odd.2 hs) this
  · rw [Finsupp.notMem_support_iff.1 hpa]; exact ⟨0, rfl⟩

/-- **No amicable pair has a power of two as a member.** -/
theorem IsAmicable.right_ne_two_pow {a b k : ℕ} (h : IsAmicable a b) : b ≠ 2 ^ k := by
  rintro rfl
  obtain ⟨hσ, hsucc, hodd, hk⟩ := h.two_pow_partner
  have hao : Odd a := Nat.odd_iff.2 (by omega)
  have hso : Odd (σ 1 a) := by rw [hσ]; exact ⟨a, by ring⟩
  obtain ⟨s, hs⟩ := isSquare_of_odd_of_sigma_odd hao hso
  have hsodd : ¬ 2 ∣ s := by
    intro hd; exact hodd (hs ▸ dvd_mul_of_dvd_left hd s)
  obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t + 1 := ⟨s / 2, by omega⟩
  have h1 : a % 4 = 1 := by
    have : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
    omega
  have h4 : 4 ∣ 2 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [pow_add]; exact dvd_mul_left 4 _
  omega

theorem IsAmicable.left_ne_two_pow {a b k : ℕ} (h : IsAmicable a b) : a ≠ 2 ^ k :=
  h.symm.right_ne_two_pow

/-- **Opposite parity.** If the members of an amicable pair have opposite parity, then the
common divisor sum `a + b` is odd, and the odd member is a perfect square. -/
theorem IsAmicable.isSquare_of_odd_of_even {a b : ℕ} (h : IsAmicable a b) (ha : Odd a)
    (hb : Even b) : IsSquare a := by
  apply isSquare_of_odd_of_sigma_odd ha
  rw [h.left]; exact ha.add_even hb

theorem IsAmicable.isSquare_of_even_of_odd {a b : ℕ} (h : IsAmicable a b) (ha : Even a)
    (hb : Odd b) : IsSquare b :=
  h.symm.isSquare_of_odd_of_even hb ha

end Amicable
