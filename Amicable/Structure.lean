/-
Structural restrictions on amicable pairs.
-/
import Amicable.Core

namespace Amicable

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Geometric identity in successor form: `p · G_k + 1 = G_k + p^k`, `G_k = ∑_{i<k} p^i`. -/
theorem geom_succ_form (p k : ℕ) :
    p * (∑ i ∈ Finset.range k, p ^ i) + 1 = (∑ i ∈ Finset.range k, p ^ i) + p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [ih]

/-- Every prime power is strictly deficient: `σ(p^k) < 2 p^k`. -/
theorem sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (k : ℕ) : σ 1 (p ^ k) < 2 * p ^ k := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  have h := geom_succ_form p k
  have h2 := hp.two_le
  have hpos : 0 < p ^ k := by positivity
  nlinarith

/-- The smaller member of an amicable pair is not a prime power. -/
theorem IsAmicable.smaller_not_prime_pow {a b p k : ℕ} (h : IsAmicable a b) (hab : a < b)
    (hp : p.Prime) : a ≠ p ^ k := by
  rintro rfl
  have := h.abundant_of_lt hab
  have := sigma_prime_pow_lt hp k
  omega

/-- No amicable pair consists of two prime powers. -/
theorem IsAmicable.not_both_prime_pow {a b : ℕ} (h : IsAmicable a b) :
    ¬ ((∃ p i, p.Prime ∧ a = p ^ i) ∧ (∃ q j, q.Prime ∧ b = q ^ j)) := by
  rintro ⟨⟨p, i, hp, rfl⟩, ⟨q, j, hq, rfl⟩⟩
  rcases Nat.lt_or_gt_of_ne h.ne with hlt | hlt
  · exact h.smaller_not_prime_pow hlt hp rfl
  · exact h.symm.smaller_not_prime_pow hlt hq rfl

/-- `1` is never a member of an amicable pair. -/
theorem IsAmicable.left_ne_one {a b : ℕ} (h : IsAmicable a b) : a ≠ 1 := by
  rintro rfl
  have h1 := h.left
  rw [sigma_one] at h1
  have := h.right_pos
  omega

/-- No member of an amicable pair is prime. -/
theorem IsAmicable.left_not_prime {a b : ℕ} (h : IsAmicable a b) : ¬ a.Prime := by
  intro hp
  have h1 := h.left
  rw [sigma_prime hp] at h1
  have hb : b = 1 := by omega
  exact h.symm.left_ne_one hb

theorem IsAmicable.right_not_prime {a b : ℕ} (h : IsAmicable a b) : ¬ b.Prime :=
  h.symm.left_not_prime

/-- Restrictions on a hypothetical prime-power partner `b = p^k`.
It must be the larger member, its partner is the geometric sum `1 + p + ⋯ + p^(k-1)`,
`σ(a) = p·a + 1`, `a` is coprime to both `p^k` and `σ(a)`, `p ∤ a`, and `k ≥ 2`, `a ≥ 2`.
(This does NOT exclude such pairs.) -/
theorem IsAmicable.prime_pow_partner {a p k : ℕ} (h : IsAmicable a (p ^ k)) (hp : p.Prime) :
    a < p ^ k ∧ a = ∑ i ∈ Finset.range k, p ^ i ∧ σ 1 a = p * a + 1 ∧
      Nat.Coprime a (p ^ k) ∧ Nat.Coprime a (σ 1 a) ∧ ¬ p ∣ a ∧ 2 ≤ k ∧ 2 ≤ a := by
  have hlt : a < p ^ k := by
    rcases Nat.lt_or_gt_of_ne h.ne with hlt | hlt
    · exact hlt
    · exact absurd rfl (h.symm.smaller_not_prime_pow hlt hp)
  have hG : a = ∑ i ∈ Finset.range k, p ^ i := by
    have h2 := h.right
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at h2
    omega
  have hσ : σ 1 a = p * a + 1 := by
    rw [h.left]; have := geom_succ_form p k; rw [← hG] at this; omega
  have hcop : ∀ c, a + c = p * a + 1 → Nat.Coprime a c := by
    intro c hc
    have g1 : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
    have g2 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
    have g3 : Nat.gcd a c ∣ p * a + 1 := hc ▸ dvd_add g1 g2
    have g4 : Nat.gcd a c ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right g1 p)).1 g3
    exact Nat.eq_one_of_dvd_one g4
  have hc1 : Nat.Coprime a (p ^ k) := hcop _ (by rw [← h.left, hσ])
  have hc2 : Nat.Coprime a (σ 1 a) := by
    rw [hσ, Nat.mul_comm]
    exact (Nat.coprime_mul_left_add_right a 1 p).mpr (Nat.coprime_one_right a)
  have ha2 : 2 ≤ a := by
    have := h.left_pos
    have h1 := h.left_ne_one
    omega
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hG; omega
    · simp at hG; omega
    · omega
  have hpa : ¬ p ∣ a := by
    intro hd
    have : p ∣ p * a + 1 := by
      rw [← hσ, h.left]
      exact dvd_add hd (dvd_pow_self p (by omega))
    have := (Nat.dvd_add_right (dvd_mul_right p a)).1 this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  exact ⟨hlt, hG, hσ, hc1, hc2, hpa, hk2, ha2⟩

/-- Power-of-two partner: the other member `a = 2^k - 1` would be odd and quasiperfect
(`σ(a) = 2a + 1`). -/
theorem IsAmicable.two_pow_partner {a k : ℕ} (h : IsAmicable a (2 ^ k)) :
    σ 1 a = 2 * a + 1 ∧ a + 1 = 2 ^ k ∧ ¬ 2 ∣ a ∧ 2 ≤ k := by
  obtain ⟨-, hG, hσ, -, -, hpa, hk2, -⟩ := h.prime_pow_partner Nat.prime_two
  have hgs := geom_succ_form 2 k
  rw [← hG] at hgs
  exact ⟨hσ, by omega, hpa, hk2⟩

end Amicable
