# AUDIT_BRIDGE: Erdős #830 amicable pairs, Lean 4 PARTIAL package

Classification: **PARTIAL**. Infinitude of amicable pairs (erdos_830.parts.i) and the A(x) questions remain open.

## Definition bridge
| Source (Formal Conjectures) | This package | Lean link |
|---|---|---|
| `IsAmicable a b`: `σ 1 a = a+b`, `σ 1 b = a+b`, `a ≠ b` | `Amicable.IsAmicable` (identical fields) | `example` in `lean/audit/AxiomsAudit.lean` |
| (no positivity in the source) | `AmicablePair`: `0<a ∧ 0<b ∧ a≠b ∧ sig a=a+b ∧ sig b=a+b` | `isAmicable_iff_amicablePair` |
| `σ 1 n` (mathlib `ArithmeticFunction.sigma`) | `sig n = ∑ d ∈ n.divisors, d` | `sig_eq_sigma` |

## Lean declaration → mathematical step
| Lean declaration | Certified statement |
|---|---|
| `amicable_of_criterion` | A(pq+r) = σ(A)(p+1)(q+1) from σ(A)+1=2A, r+1=PQ, A(P+Q)=PQ (proved by `linear_combination` over ℤ), together with multiplicativity |
| `euler_rule` | 2^n = 2^m·2^(n−m), P=B(D+1), Q=BD(D+1) give the balance identity; p,q,r are odd because P is even; p<q because B<BD |
| `bilinear_iff_factorization` | (Ux−D)(Uy−D)−D² = U(Uxy−D(x+y)); reverse direction cancels U ≠ 0 via `mul_left_cancel₀` |
| `bilinear_factors_pos` | (Ux−D)y = Dx and (Uy−D)x = Dy, whose right sides are positive, then `pos_of_mul_pos_left` |
| `amicable_iff_sigma_product` | σ(Dpq) = σ(D)(p+1)(q+1) and σ(Dr) = σ(D)(r+1); cancel σ(D) > 0 (`sigma_pos`); distinctness from pq < r |
| `balance_iff_int` / `amicable_iff_euler_balance` | over ℤ: (2D−S)X − DT = −(SX − Dpq − Dr) − D(r+1−X), so each direction is `linear_combination` |
| `IsAmicable.base_deficient` | (2D−σD)·X = D·T > 0 with X > 0 ⇒ 2D−σD > 0 |
| `IsAmicable.base_factorization` | U = 2D−σD > 0; apply the bilinear lemmas with x=p+1, y=q+1; e ≥ 1 ⇒ d ≤ de = D² |
| `amicable_two_pow_iff` | σ(2ⁿ)+1 = 2·2ⁿ ⇒ U = 1; then `bilinear_iff_factorization` with U = 1 |
| `ordered_prime_pow_factors` | P prime, d<e, d·e=P^N: d ∣ P^N ⇒ d=P^m, m≤N (`Nat.dvd_prime_pow`); cancel P^m>0 (`Nat.eq_of_mul_eq_mul_left`) ⇒ e=P^(N−m); N−m≤m would give e≤d (`Nat.pow_le_pow_right`), so 2m<N |
| `ordered_two_pow_factors` | corollary: `ordered_prime_pow_factors Nat.prime_two` with N=2n, then omega turns 2m<2n into m<n (public signature unchanged, checked by `#check`/`example`). Original argument: d ∣ 2^(2n) ⇒ d = 2^m (`Nat.dvd_prime_pow`); cancel 2^m to get e = 2^(2n−m); n ≤ m would give e ≤ d |
| `euler_converse` | `amicable_two_pow_iff` ⇒ (p+1−2ⁿ)(q+1−2ⁿ) = 4ⁿ; the factors are positive (`bilinear_factors_pos`, U = 1); write p+1 = 2ⁿ+d, q+1 = 2ⁿ+e; use `ordered_two_pow_factors`; m = 0 would make p = 2ⁿ even |
| `thabit_rule` | `euler_rule` with m=k−1, n=k, T=3 |
| `sigma_220` … `sigma_18416` | σ by prime-power and coprime factorization; primality and gcd by `norm_num` |
| `sigma_prime_pow_lt` | p·G_k+1 = G_k+p^k (`geom_succ_form`) ⇒ σ(p^k) < 2p^k |
| `prime_pow_partner` | σ(p^k) = G_k + p^k ⇒ a = G_k, σ(a) = pa+1; gcd divides pa+1 and pa, hence 1 |
| `isSquare_of_odd_of_sigma_odd` | σ(a) = ∏_p ∑_{i≤e_p} p^i; for odd p each factor ≡ e_p+1 (mod 2) ⇒ all e_p even ⇒ square (`Nat.isSquare_iff_even_factorization`) |
| `isSquare_of_odd_of_even` | a odd, b even ⇒ σ(a)=a+b odd ⇒ a square (by `isSquare_of_odd_of_sigma_odd`) |
| `right_ne_two_pow` | b=2^k ⇒ a=2^k−1 is odd with σ(a)=2a+1 odd ⇒ a is an odd square ≡ 1 (mod 4), but a ≡ 3 (mod 4) since k ≥ 2 |

## Five certificate checks
(220,284,504), (1184,1210,2394), (2620,2924,5544), (5020,5564,10584), (17296,18416,35712). Each is a
kernel-checked Lean theorem (`amicable_*`). No Python or external numeric certificate is used.

## External Theorems Ledger
| Paper (Authors, Year, ID) | Exact Numbered Statement | Required Parameter Range | Our Instantiated Parameters |
|---|---|---|---|
| None | **Zero external theorems used.** Everything is in Lean 4 v4.37.1 + mathlib v4.37.1 | N/A | N/A |

Euler's and Thabit's rules are classical, but they are proved here from scratch, not imported.

## Axioms audit (iteration 4)
| Check | Command | Result |
|---|---|---|
| Clean build | `cd lean && rm -rf .lake/build && lake build` | exit 0, 23 s, 6 modules rebuilt (`logs/build_cold.log`, `logs/build_cold.status`) |
| Named axiom audit | `lake env lean -M 3072 audit/AxiomsAudit.lean` | exit 0. 73/73 theorem declarations of Core(15)/Generation(18)/Examples(25)/Structure(9)/Parity(6), each `[propext, Classical.choice, Quot.sound]` (`logs/axioms_audit.log`) |
| Environment coverage | `lake env lean -M 3072 audit/Coverage.lean` | exit 0. 6 modules, 125 constants checked against the whitelist, 0 custom axioms. 76 public theorems = the 73 audited ones + 3 structure projections (`logs/coverage.log`) |
| Forbidden tokens | whole-word grep of `Amicable.lean Amicable/*.lean` for sorry/sorryAx/admit/native_decide/axiom/unsafe/implemented_by/extern/opaque/partial/debug/skipKernelTC/ofReduceBool | 0 hits |
| Internal names | case-insensitive grep for eva/oracle/thread_/worker/iteration/card_/claude//Users in Lean sources, audits and lakefile | 2 reviewed false positives (`Multiplicative evaluation`, `Reusable evaluation` in Core.lean comments). 0 real hits. Logs contain 0 `/Users` paths |
| Declarations | grep of the 5 substantive modules | 73 theorems + 2 defs (`sig`, `AmicablePair`) + 1 structure (`IsAmicable`) = 76. The root `Amicable.lean` is an aggregator with imports only |

## Exact scope
Unresolved: infinitude (erdos_830.parts.i), all counting bounds on A(x), and the exclusion of a single larger odd prime-power member. The package proves the necessary conditions for an odd prime-power member (`prime_pow_partner`) but does not exclude one. Infinitude and the bounds on A(x) are not addressed.

## Python certificates
No Python or other external certificates are used. The certificate-field-to-lemma mapping is therefore vacuous, and every numeric check is a Lean theorem.

## Frozen fallback
`frozen/iteration3.tar.gz` (sha256 `3c1de41b74ad45b4bb5ba63ec5eedece4a052d46fe1b4e58902fce31141587d5`) contains the full iteration-3 release. Relative to it, the only source change is in `Amicable/Generation.lean`: `ordered_prime_pow_factors` was added and the body of `ordered_two_pow_factors` now uses it.

## Python mathematical certificates
None exist in this release. Earlier exploratory Python work is not a proof dependency.
