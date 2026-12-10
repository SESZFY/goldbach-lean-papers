import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace NearBalancedAngular

open scoped Classical

noncomputable def balanced (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p : ℕ => p.Prime ∧
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q ∧ q ^ 47 ≤ r ^ 53)

noncomputable def bulk (N T : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p : ℕ => p.Prime ∧
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r * q ∧
      T < r * q ∧ (r * q).Coprime N ∧ (r * q) ^ 47 ≤ r ^ 100)

theorem angular_window {r q : ℕ} (hr : 0 < r) :
    (r * q) ^ 47 ≤ r ^ 100 ↔ q ^ 47 ≤ r ^ 53 := by
  rw [mul_pow, show (100 : ℕ) = 47 + 53 by decide, pow_add]
  exact Nat.mul_le_mul_left_iff (pow_pos hr 47)

theorem bulk_subset (N T : ℕ) : bulk N T ⊆ balanced N := by
  intro p hp
  obtain ⟨hpN, hprime, r, q, hr, hq, hlt, hN, _, _, hwindow⟩ :=
    Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpN, hprime, r, q, hr, hq, hlt.le, hN,
    (angular_window hr.pos).mp hwindow⟩

theorem balanced_card_le (N T : ℕ) :
    (balanced N).card ≤ (bulk N T).card + T + N.sqrt + N.primeFactors.card := by
  classical
  let small := (Finset.Icc 1 T).image (fun m => N - m)
  let squares := (Finset.Icc 1 N.sqrt).image (fun r => N - r * r)
  have cover : balanced N ⊆ ((bulk N T ∪ small) ∪ squares) ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hpN, hprime, r, q, hr, hq, hrq, hN, ha⟩ := Finset.mem_filter.mp hp
    by_cases hsmall : r * q ≤ T
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨r * q, Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hr.pos hq.pos, hsmall⟩, by omega⟩
    by_cases heq : r = q
    · subst q
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      have hroot : r ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
      exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr.pos, hroot⟩, by omega⟩
    by_cases hdiv : p ∣ N
    · apply Finset.mem_union_right
      exact Nat.mem_primeFactors.mpr ⟨hprime, hdiv, by have := hprime.pos; omega⟩
    have hc : (r * q).Coprime N := by
      rw [hN, Nat.coprime_add_self_right, Nat.coprime_comm, hprime.coprime_iff_not_dvd]
      intro h
      exact hdiv (hN ▸ dvd_add (dvd_refl p) h)
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨hpN, hprime, r, q, hr, hq, lt_of_le_of_ne hrq heq,
      hN, Nat.lt_of_not_ge hsmall, hc, (angular_window hr.pos).mpr ha⟩
  have hs : small.card ≤ T := by
    simpa [small] using (Finset.card_image_le
      (f := fun m => N - m) (s := Finset.Icc 1 T))
  have hd : squares.card ≤ N.sqrt := by
    simpa [squares] using (Finset.card_image_le
      (f := fun r => N - r * r) (s := Finset.Icc 1 N.sqrt))
  have h₁ := Finset.card_le_card cover
  have h₂ := Finset.card_union_le ((bulk N T ∪ small) ∪ squares) N.primeFactors
  have h₃ := Finset.card_union_le (bulk N T ∪ small) squares
  have h₄ := Finset.card_union_le (bulk N T) small
  omega

theorem angular_boundary_ne {r q : ℕ} (hr : r.Prime) (hq : q.Prime) :
    q ^ 47 ≠ r ^ 53 := by
  intro h
  have hd : q ∣ r ^ 53 := h ▸ dvd_pow_self q (by decide : 47 ≠ 0)
  have heq : q = r := Nat.prime_eq_prime_of_dvd_pow hq hr hd
  subst q
  exact (Nat.pow_lt_pow_right hr.one_lt (by decide : 47 < 53)).ne h

theorem balanced_card_le_log (N T : ℕ) (hN : 0 < N) :
    (balanced N).card ≤ (bulk N T).card + T + N.sqrt + Nat.log 2 N := by
  have hp : (∏ _p ∈ N.primeFactors, (2 : ℕ)) ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.prod_le_prod fun p h => (Nat.prime_of_mem_primeFactors h).two_le
  have hd : 2 ^ N.primeFactors.card ≤ N := by
    simpa using hp.trans (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  exact (balanced_card_le N T).trans (Nat.add_le_add_left
    (Nat.le_log_of_pow_le (by decide) hd) _)

theorem balanced_card_le_sqrt (N T : ℕ) (hN : 16 ≤ N) :
    (balanced N).card ≤ (bulk N T).card + T + 2 * N.sqrt := by
  have sqpow (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith only [ih, Nat.mul_le_mul_right k hk, hk]
  have hlog : Nat.log 2 N ≤ N.sqrt := by
    apply Nat.le_sqrt.mpr
    by_cases h : 4 ≤ Nat.log 2 N
    · exact (sqpow _ h).trans (Nat.pow_log_le_self 2 (by omega))
    · have hsmall : Nat.log 2 N ≤ 4 := by omega
      exact (Nat.mul_le_mul hsmall hsmall).trans hN
  have h := balanced_card_le_log N T (by omega)
  omega

open Filter in
theorem discarded_negligible (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((balanced N).card : ℝ) ≤
      ((bulk N N.sqrt).card : ℝ) + δ * N / (Real.log N) ^ 2 := by
  have hlim := (isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0 : ℝ) < 1 / 2)).bound (div_pos hδ (by norm_num : (0 : ℝ) < 3))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim,
    eventually_ge_atTop (16 : ℕ)] with N hlog hN
  have hs : (0 : ℝ) ≤ N := by positivity
  have hlpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  change ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ δ / 3 * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hlog
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (N : ℝ))
  have hsquare := Real.sq_sqrt hs
  have herror : 3 * Real.sqrt N ≤ δ * N / (Real.log N) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlpos)).mpr
    calc
      3 * Real.sqrt N * (Real.log N) ^ 2 ≤ 3 * (Real.sqrt N * (δ / 3 * Real.sqrt N)) := by
        linarith only [hmul]
      _ = δ * (Real.sqrt N) ^ 2 := by ring
      _ = δ * N := by rw [hsquare]
  have hcount : ((balanced N).card : ℝ) ≤ (bulk N N.sqrt).card + (N.sqrt : ℝ) +
      2 * (N.sqrt : ℝ) := by exact_mod_cast balanced_card_le_sqrt N N.sqrt hN
  linarith only [hcount, herror, Real.nat_sqrt_le_real_sqrt (a := N)]

noncomputable def twinFactor (l : ℕ) : ℝ :=
  if l.Prime ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1

noncomputable def scale (N : ℕ) : ℝ :=
  (∏' l : ℕ, twinFactor l) *
    (∏ l ∈ (Finset.Icc 3 N).filter (fun l : ℕ => l.Prime ∧ l ∣ N),
      ((l : ℝ) - 1) / ((l : ℝ) - 2)) * N / (Real.log N) ^ 2

open Filter in
theorem twin_product_lower : (1 / 2 : ℝ) ≤ ∏' l : ℕ, twinFactor l := by
  have hp (k : ℕ) : ((k : ℝ) + 2) / (2 * (k + 1)) ≤
      ∏ l ∈ Finset.range (k + 3), twinFactor l := by
    induction k with
    | zero => norm_num [Finset.prod_range_succ, twinFactor]
    | succ k ih =>
      rw [show k + 1 + 3 = k + 3 + 1 by omega, Finset.prod_range_succ, Nat.cast_succ]
      have hden : 0 < (k : ℝ) + 2 := by positivity
      have hnon : 0 ≤ 1 - 1 / ((k : ℝ) + 2) ^ 2 := by
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
        nlinarith only [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
      have hfactor : 1 - 1 / ((k : ℝ) + 2) ^ 2 ≤ twinFactor (k + 3) := by
        unfold twinFactor
        split_ifs
        · push_cast
          ring_nf <;> exact le_rfl
        · linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg ((k : ℝ) + 2))]
      calc
        _ = (((k : ℝ) + 2) / (2 * (k + 1))) * (1 - 1 / ((k : ℝ) + 2) ^ 2) := by
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
          field_simp [h1, h2, hden.ne'] <;> ring
        _ ≤ _ := mul_le_mul ih hfactor hnon (ih.trans' (by positivity))
  by_cases hm : Multipliable twinFactor
  · have ht := hm.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 3)
    apply ge_of_tendsto ht
    filter_upwards with k
    apply le_trans _ (hp k)
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · rw [tprod_eq_one_of_not_multipliable hm]
    norm_num

theorem scale_lower (N : ℕ) :
    (1 / 2 : ℝ) * N / (Real.log N) ^ 2 ≤ scale N := by
  unfold scale
  have hlocal : 1 ≤ ∏ l ∈ (Finset.Icc 3 N).filter (fun l : ℕ => l.Prime ∧ l ∣ N),
      ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
    apply Finset.one_le_prod₀
    intro l hl
    have hl3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
    have hl3' : (3 : ℝ) ≤ l := by exact_mod_cast hl3
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul twin_product_lower hlocal zero_le_one
      (le_trans (by norm_num) twin_product_lower)

open Filter in
theorem discarded_relative (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((balanced N).card : ℝ) ≤
      ((bulk N N.sqrt).card : ℝ) + δ * scale N := by
  filter_upwards [discarded_negligible (δ / 2) (by positivity)] with N hN
  have hs := mul_le_mul_of_nonneg_left (scale_lower N) hδ.le
  calc
    _ ≤ _ := hN
    _ = ((bulk N N.sqrt).card : ℝ) + δ * ((1 / 2 : ℝ) * N / (Real.log N) ^ 2) := by ring
    _ ≤ _ := add_le_add_right hs _

theorem angular_coefficient_comparison :
    (58 / 10 : ℝ) * Real.log (53 / 47) < 697 / 1000 ∧
    697 / 1000 < (5802 / 1000 : ℝ) * Real.log (53 / 47) := by
  have h := Real.sum_range_sub_log_div_le (x := 3 / 50) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

end NearBalancedAngular
