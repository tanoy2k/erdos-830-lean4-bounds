/-
Euler's generalized rule and Thabit ibn Qurra's rule for amicable pairs.
-/
import Amicable.Core

namespace Amicable

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- `σ(2^n) + 1 = 2 · 2^n`. -/
theorem sigma_two_pow_succ (n : ℕ) : σ 1 (2 ^ n) + 1 = 2 * 2 ^ n := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_right_comm, ih, pow_succ]; ring

theorem coprime_two_pow_of_odd {n x : ℕ} (hx : ¬ 2 ∣ x) : (2 ^ n).Coprime x :=
  Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hx)

/-- **Euler's rule.** For `n > m ≥ 1`, `T = 2^(n-m) + 1`, `p = 2^m T - 1`, `q = 2^n T - 1`,
`r = 2^(m+n) T^2 - 1`: if `p, q, r` are prime then `(2^n p q, 2^n r)` is amicable. -/
theorem euler_rule {m n p q r : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hpdef : p = 2 ^ m * (2 ^ (n - m) + 1) - 1)
    (hqdef : q = 2 ^ n * (2 ^ (n - m) + 1) - 1)
    (hrdef : r = 2 ^ (m + n) * (2 ^ (n - m) + 1) ^ 2 - 1)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    IsAmicable (2 ^ n * p * q) (2 ^ n * r) := by
  set B := 2 ^ m with hB
  set D := 2 ^ (n - m) with hD
  have hAD : 2 ^ n = B * D := by
    rw [hB, hD, ← pow_add, Nat.add_sub_cancel' hmn.le]
  have hBpos : 0 < B := by positivity
  have hDpos : 0 < D := by positivity
  have hP : p + 1 = B * (D + 1) := by
    rw [hpdef]; exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hQ : q + 1 = (B * D) * (D + 1) := by
    rw [hqdef, hAD]; exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hR : r + 1 = (p + 1) * (q + 1) := by
    rw [hP, hQ, hrdef, pow_add, ← hB, hAD]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))]; ring
  have h2B : 2 ∣ B := by
    rw [hB]; exact dvd_pow_self 2 (by omega)
  have hpodd : ¬ 2 ∣ p := by
    intro h
    have : 2 ∣ p + 1 := by rw [hP]; exact Dvd.dvd.mul_right h2B _
    omega
  have hqodd : ¬ 2 ∣ q := by
    intro h
    have : 2 ∣ q + 1 := by rw [hQ, Nat.mul_assoc]; exact Dvd.dvd.mul_right h2B _
    omega
  have hrodd : ¬ 2 ∣ r := by
    intro h
    have : 2 ∣ r + 1 := by rw [hR, hP]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h2B _) _
    omega
  have hpq : p ≠ q := by
    intro h
    have h1 : B * (D + 1) = (B * D) * (D + 1) := by rw [← hP, ← hQ, h]
    have h2 : B < B * D := by
      rw [← hAD, hB]; exact Nat.pow_lt_pow_right (by norm_num) hmn
    have h3 : B * (D + 1) < (B * D) * (D + 1) := Nat.mul_lt_mul_of_pos_right h2 (by omega)
    omega
  have hbal : 2 ^ n * ((p + 1) + (q + 1)) = (p + 1) * (q + 1) := by
    rw [hP, hQ, hAD]; ring
  exact amicable_of_criterion hp hq hr hpq (coprime_two_pow_of_odd hpodd)
    (coprime_two_pow_of_odd hqodd) (coprime_two_pow_of_odd hrodd) (sigma_two_pow_succ n) hR hbal

/-- **Thabit ibn Qurra's rule** (Euler with `n = m + 1`, `T = 3`). For `k ≥ 2`, with
`p = 3·2^(k-1) - 1`, `q = 3·2^k - 1`, `r = 9·2^(2k-1) - 1` all prime,
`(2^k p q, 2^k r)` is amicable. -/
theorem thabit_rule {k p q r : ℕ} (hk : 2 ≤ k)
    (hpdef : p = 3 * 2 ^ (k - 1) - 1) (hqdef : q = 3 * 2 ^ k - 1)
    (hrdef : r = 9 * 2 ^ (2 * k - 1) - 1)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    IsAmicable (2 ^ k * p * q) (2 ^ k * r) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsub : j + 1 - j = 1 := by omega
  have h2k : 2 * (j + 1) - 1 = j + (j + 1) := by omega
  refine euler_rule (m := j) (n := j + 1) (by omega) (by omega) ?_ ?_ ?_ hp hq hr
  · rw [hpdef, hsub]; simp; ring_nf
  · rw [hqdef, hsub]; ring_nf
  · rw [hrdef, hsub, h2k]; ring_nf

/-! ### Arbitrary-base Euler characterization

A reusable integer brick (`bilinear_iff_factorization`) turns the bilinear balance
`U x y = D (x + y)` into the divisor equation `(U x - D)(U y - D) = D^2`. -/

theorem bilinear_iff_factorization (D U x y : ℤ) (hU : 0 < U) :
    U * x * y = D * (x + y) ↔ (U * x - D) * (U * y - D) = D ^ 2 := by
  constructor
  · intro h; linear_combination U * h
  · intro h
    apply mul_left_cancel₀ hU.ne'
    linear_combination h

theorem bilinear_factors_pos {D U x y : ℤ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (h : U * x * y = D * (x + y)) : 0 < U * x - D ∧ 0 < U * y - D := by
  have h1 : (U * x - D) * y = D * x := by linear_combination h
  have h2 : (U * y - D) * x = D * y := by linear_combination h
  have p1 : 0 < (U * x - D) * y := by rw [h1]; positivity
  have p2 : 0 < (U * y - D) * x := by rw [h2]; positivity
  exact ⟨pos_of_mul_pos_left p1 hy.le, pos_of_mul_pos_left p2 hx.le⟩

theorem bilinear_factor_dvd {D U x y : ℤ} (hU : 0 < U) (h : U * x * y = D * (x + y)) :
    (U * x - D) ∣ D ^ 2 ∧ (U * y - D) ∣ D ^ 2 := by
  have hf := (bilinear_iff_factorization D U x y hU).1 h
  exact ⟨⟨U * y - D, hf.symm⟩, ⟨U * x - D, by rw [← hf]; ring⟩⟩

theorem bilinear_bound {D U x y : ℤ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y) (hU : 0 < U)
    (h : U * x * y = D * (x + y)) : U * x ≤ D ^ 2 + D ∧ U * y ≤ D ^ 2 + D := by
  have hf := (bilinear_iff_factorization D U x y hU).1 h
  obtain ⟨d1, e1⟩ := bilinear_factors_pos hD hx hy h
  constructor <;> nlinarith

theorem amicable_iff_sigma_product {D p q r : ℕ} (hD : 0 < D) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hDp : D.Coprime p) (hDq : D.Coprime q) (hDr : D.Coprime r) :
    IsAmicable (D * p * q) (D * r) ↔
      (r + 1 = (p + 1) * (q + 1) ∧ σ 1 D * ((p + 1) * (q + 1)) = D * p * q + D * r) := by
  have e1 := sigma_mul_two_primes hp hq hpq hDp hDq
  have e2 := sigma_mul_prime hr hDr
  constructor
  · intro h
    have h1 := h.left
    have h2 := h.right
    rw [e1] at h1
    rw [e2] at h2
    refine ⟨?_, h1⟩
    have hS : 0 < σ 1 D := sigma_pos 1 D hD.ne'
    exact (Nat.eq_of_mul_eq_mul_left hS (h2.trans h1.symm))
  · rintro ⟨hR, h1⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hlt : p * q < r := by nlinarith
    refine ⟨by rw [e1, h1], by rw [e2, hR, h1], ?_⟩
    rw [Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left hlt hD).ne

/-- Pure polynomial step: under `r + 1 = (p+1)(q+1)`, the σ-product identity is equivalent
to the deficiency balance `(2D - S)(p+1)(q+1) = D((p+1)+(q+1))` over `ℤ`. -/
theorem balance_iff_int (D S p q r : ℤ) (hr : r + 1 = (p + 1) * (q + 1)) :
    S * ((p + 1) * (q + 1)) = D * p * q + D * r ↔
      ((2 * D) - S) * ((p + 1) * (q + 1)) = D * ((p + 1) + (q + 1)) := by
  constructor
  · intro h; linear_combination (-1 : ℤ) * h - D * hr
  · intro h; linear_combination (-1 : ℤ) * h - D * hr

/-- **Arbitrary-base Euler characterization.** For a positive base `D`, distinct primes `p, q`,
a prime `r`, and `D` coprime to `p, q, r`:
`(D p q, D r)` is amicable iff `r + 1 = (p+1)(q+1)` and
`(2D - σ(D)) (p+1)(q+1) = D ((p+1) + (q+1))`, with the subtraction taken in `ℤ`. -/
theorem amicable_iff_euler_balance {D p q r : ℕ} (hD : 0 < D) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hDp : D.Coprime p) (hDq : D.Coprime q) (hDr : D.Coprime r) :
    IsAmicable (D * p * q) (D * r) ↔
      (r + 1 = (p + 1) * (q + 1) ∧
        ((2 * (D : ℤ)) - ((σ 1 D : ℕ) : ℤ)) * (((p : ℤ) + 1) * ((q : ℤ) + 1)) =
          (D : ℤ) * (((p : ℤ) + 1) + ((q : ℤ) + 1))) := by
  rw [amicable_iff_sigma_product hD hp hq hr hpq hDp hDq hDr]
  constructor
  · rintro ⟨hR, h⟩
    have hR' : (r : ℤ) + 1 = ((p : ℤ) + 1) * ((q : ℤ) + 1) := by exact_mod_cast hR
    have h' : ((σ 1 D : ℕ) : ℤ) * (((p : ℤ) + 1) * ((q : ℤ) + 1)) =
        (D : ℤ) * p * q + (D : ℤ) * r := by exact_mod_cast h
    exact ⟨hR, (balance_iff_int _ _ _ _ _ hR').1 h'⟩
  · rintro ⟨hR, h⟩
    have hR' : (r : ℤ) + 1 = ((p : ℤ) + 1) * ((q : ℤ) + 1) := by exact_mod_cast hR
    have h' := (balance_iff_int _ _ _ _ _ hR').2 h
    exact ⟨hR, by exact_mod_cast h'⟩

/-- Necessary condition: the base of such a pair is deficient, `σ(D) < 2D`. -/
theorem IsAmicable.base_deficient {D p q r : ℕ} (hD : 0 < D) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hDp : D.Coprime p) (hDq : D.Coprime q) (hDr : D.Coprime r)
    (h : IsAmicable (D * p * q) (D * r)) : σ 1 D < 2 * D := by
  obtain ⟨-, hb⟩ := (amicable_iff_euler_balance hD hp hq hr hpq hDp hDq hDr).1 h
  have hX : (0 : ℤ) < ((p : ℤ) + 1) * ((q : ℤ) + 1) := by positivity
  have hT : (0 : ℤ) < (D : ℤ) * (((p : ℤ) + 1) + ((q : ℤ) + 1)) := by positivity
  rw [← hb] at hT
  have := pos_of_mul_pos_left hT hX.le
  have : ((σ 1 D : ℕ) : ℤ) < 2 * (D : ℤ) := by linarith
  exact_mod_cast this

/-- Ordering: `r + 1 = (p+1)(q+1)` forces `r = pq + p + q` and `D p q < D r` for `D > 0`. -/
theorem euler_order {D p q r : ℕ} (hD : 0 < D) (hR : r + 1 = (p + 1) * (q + 1)) :
    r = p * q + p + q ∧ (0 < p → 0 < q → D * p * q < D * r) := by
  have hr : r = p * q + p + q := by
    have : (p + 1) * (q + 1) = (p * q + p + q) + 1 := by ring
    omega
  refine ⟨hr, fun hp hq => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hD

/-- **Fixed-base divisor reduction.** With `U = 2D - σ(D) > 0`, every such amicable pair gives
positive integers `d = U(p+1) - D`, `e = U(q+1) - D` with `d e = D^2`, and
`U(p+1), U(q+1) ≤ D^2 + D`. So for fixed `D` only finitely many `p, q` are possible. -/
theorem IsAmicable.base_factorization {D p q r : ℕ} (hD : 0 < D) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hDp : D.Coprime p) (hDq : D.Coprime q) (hDr : D.Coprime r)
    (h : IsAmicable (D * p * q) (D * r)) :
    let U : ℤ := (2 * (D : ℤ)) - ((σ 1 D : ℕ) : ℤ)
    0 < U ∧ 0 < U * ((p : ℤ) + 1) - D ∧ 0 < U * ((q : ℤ) + 1) - D ∧
      (U * ((p : ℤ) + 1) - D) * (U * ((q : ℤ) + 1) - D) = (D : ℤ) ^ 2 ∧
      U * ((p : ℤ) + 1) ≤ (D : ℤ) ^ 2 + D ∧ U * ((q : ℤ) + 1) ≤ (D : ℤ) ^ 2 + D := by
  intro U
  have hdef := h.base_deficient hD hp hq hr hpq hDp hDq hDr
  have hU : 0 < U := by
    have : ((σ 1 D : ℕ) : ℤ) < 2 * (D : ℤ) := by exact_mod_cast hdef
    show 0 < (2 * (D : ℤ)) - ((σ 1 D : ℕ) : ℤ); linarith
  obtain ⟨-, hb⟩ := (amicable_iff_euler_balance hD hp hq hr hpq hDp hDq hDr).1 h
  have hbil : U * ((p : ℤ) + 1) * ((q : ℤ) + 1) = (D : ℤ) * (((p : ℤ) + 1) + ((q : ℤ) + 1)) := by
    rw [← hb, mul_assoc]
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hx : (0 : ℤ) < (p : ℤ) + 1 := by positivity
  have hy : (0 : ℤ) < (q : ℤ) + 1 := by positivity
  obtain ⟨f1, f2⟩ := bilinear_factors_pos hD' hx hy hbil
  obtain ⟨b1, b2⟩ := bilinear_bound hD' hx hy hU hbil
  exact ⟨hU, f1, f2, (bilinear_iff_factorization _ _ _ _ hU).1 hbil, b1, b2⟩

/-- **Power-of-two base.** For odd distinct primes `p, q` and an odd prime `r`:
`(2^n p q, 2^n r)` is amicable iff `r + 1 = (p+1)(q+1)` and
`(p + 1 - 2^n)(q + 1 - 2^n) = 4^n` over `ℤ`. -/
theorem amicable_two_pow_iff {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hp2 : ¬ 2 ∣ p) (hq2 : ¬ 2 ∣ q) (hr2 : ¬ 2 ∣ r) :
    IsAmicable (2 ^ n * p * q) (2 ^ n * r) ↔
      (r + 1 = (p + 1) * (q + 1) ∧
        (((p : ℤ) + 1) - (2 : ℤ) ^ n) * (((q : ℤ) + 1) - (2 : ℤ) ^ n) = ((2 : ℤ) ^ n) ^ 2) := by
  rw [amicable_iff_euler_balance (by positivity) hp hq hr hpq (coprime_two_pow_of_odd hp2)
    (coprime_two_pow_of_odd hq2) (coprime_two_pow_of_odd hr2)]
  have hS : ((σ 1 (2 ^ n) : ℕ) : ℤ) + 1 = 2 * (2 : ℤ) ^ n := by
    exact_mod_cast sigma_two_pow_succ n
  have hU : (2 * ((2 ^ n : ℕ) : ℤ)) - ((σ 1 (2 ^ n) : ℕ) : ℤ) = 1 := by
    push_cast; linarith
  rw [hU]
  push_cast
  have key := bilinear_iff_factorization ((2 : ℤ) ^ n) 1 ((p : ℤ) + 1) ((q : ℤ) + 1) one_pos
  simp only [one_mul] at key
  rw [← key, one_mul]

/-- **Ordered factor pairs of a prime power.** For `P` prime, `d < e` and `d e = P^N` force
`d = P^m`, `e = P^(N-m)` with `2m < N`. Independent of the amicable-pair development. -/
theorem ordered_prime_pow_factors {P N d e : ℕ} (hP : P.Prime) (hlt : d < e)
    (hmul : d * e = P ^ N) : ∃ m : ℕ, 2 * m < N ∧ d = P ^ m ∧ e = P ^ (N - m) := by
  have hdvd : d ∣ P ^ N := ⟨e, hmul.symm⟩
  obtain ⟨m, hm, hdm⟩ := (Nat.dvd_prime_pow hP).1 hdvd
  have hem : e = P ^ (N - m) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hP.pos m)
    calc P ^ m * e = d * e := by rw [hdm]
      _ = P ^ N := hmul
      _ = P ^ m * P ^ (N - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  refine ⟨m, ?_, hdm, hem⟩
  by_contra hnm
  have h1 : N - m ≤ m := by omega
  have h2 : P ^ (N - m) ≤ P ^ m := Nat.pow_le_pow_right hP.pos h1
  rw [hdm, hem] at hlt
  omega

/-- Ordered factor recovery: `d < e`, `d e = 2^(2n)` ⇒ `d = 2^m`, `e = 2^(2n-m)` with `m < n`.
Special case `P = 2`, `N = 2n` of `ordered_prime_pow_factors`. -/
theorem ordered_two_pow_factors {n d e : ℕ} (hlt : d < e) (hprod : d * e = 2 ^ (2 * n)) :
    ∃ m, m < n ∧ d = 2 ^ m ∧ e = 2 ^ (2 * n - m) := by
  obtain ⟨m, hm, hd, he⟩ := ordered_prime_pow_factors Nat.prime_two hlt hprod
  exact ⟨m, by omega, hd, he⟩

/-- **Converse of Euler's rule** (power-of-two shape). If odd primes `p < q` and an odd prime `r`
give an amicable pair `(2^n p q, 2^n r)`, then `p + 1 = 2^n + 2^m`, `q + 1 = 2^n + 2^(2n-m)`
with `1 ≤ m < n`, and `r + 1 = (p+1)(q+1)`; i.e. it is exactly Euler's construction. -/
theorem euler_converse {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hp2 : ¬ 2 ∣ p) (hq2 : ¬ 2 ∣ q) (hr2 : ¬ 2 ∣ r)
    (h : IsAmicable (2 ^ n * p * q) (2 ^ n * r)) :
    ∃ m, 1 ≤ m ∧ m < n ∧ p + 1 = 2 ^ n + 2 ^ m ∧ q + 1 = 2 ^ n + 2 ^ (2 * n - m) ∧
      r + 1 = (p + 1) * (q + 1) := by
  obtain ⟨hR, hf⟩ := (amicable_two_pow_iff hp hq hr hpq.ne hp2 hq2 hr2).1 h
  have hbil : 1 * ((p : ℤ) + 1) * ((q : ℤ) + 1) = (2 : ℤ) ^ n * (((p : ℤ) + 1) + ((q : ℤ) + 1)) :=
    (bilinear_iff_factorization _ 1 _ _ one_pos).2 (by simpa only [one_mul] using hf)
  obtain ⟨f1, f2⟩ := bilinear_factors_pos (by positivity) (by positivity) (by positivity) hbil
  have hA1 : 2 ^ n < p + 1 := by
    have : (((2 ^ n : ℕ)) : ℤ) < (p : ℤ) + 1 := by push_cast; linarith
    exact_mod_cast this
  have hA2 : 2 ^ n < q + 1 := by
    have : (((2 ^ n : ℕ)) : ℤ) < (q : ℤ) + 1 := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨d, hd⟩ : ∃ d, p + 1 = 2 ^ n + d := ⟨p + 1 - 2 ^ n, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, q + 1 = 2 ^ n + e := ⟨q + 1 - 2 ^ n, by omega⟩
  have hp' : (p : ℤ) + 1 = (2 : ℤ) ^ n + d := by exact_mod_cast hd
  have hq' : (q : ℤ) + 1 = (2 : ℤ) ^ n + e := by exact_mod_cast he
  have hde' : (d : ℤ) * e = (2 : ℤ) ^ (2 * n) := by
    rw [hp', hq'] at hf
    rw [mul_comm 2 n, pow_mul]
    linear_combination hf
  have hde : d * e = 2 ^ (2 * n) := by exact_mod_cast hde'
  obtain ⟨m, hm, hdm, hem⟩ := ordered_two_pow_factors (by omega) hde
  refine ⟨m, ?_, hm, by rw [hd, hdm], by rw [he, hem], hR⟩
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    apply hp2
    have : p = 2 ^ (k + 1) := by rw [hdm] at hd; simp at hd; omega
    rw [this, pow_succ]; exact dvd_mul_left 2 _
  · exact h0
end Amicable
