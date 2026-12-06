import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1

-- Step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.H3: hypothesis H3 of reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1
-- Credit: @Necro205

open Finset EuclideanGeometry Erdos827
open scoped Classical
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1
  (ext2 sq_sum_ne_zero ne_sq_sum_ne_zero collinear_le_two)

private lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma card_triple_le (x y z : ℝ²) :
    ({x, y, z} : Finset ℝ²).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

private lemma quad_distinct {Q : Finset ℝ²} {b₁ b₂ b₃ b₄ : ℝ²}
    (hcard : Q.card = 4) (hQ : Q = {b₁, b₂, b₃, b₄}) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  subst hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
  · have : ({b₁, b₁, b₃, b₄} : Finset ℝ²).card ≤ 3 := by
      rw [Finset.insert_idem]; exact card_triple_le _ _ _
    omega
  · have hset : ({b₁, b₂, b₁, b₄} : Finset ℝ²) = {b₁, b₂, b₄} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset] at hcard
    have := card_triple_le b₁ b₂ b₄
    omega
  · have hset : ({b₁, b₂, b₃, b₁} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset] at hcard
    have := card_triple_le b₁ b₂ b₃
    omega
  · have hset : ({b₁, b₂, b₂, b₄} : Finset ℝ²) = {b₁, b₂, b₄} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset] at hcard
    have := card_triple_le b₁ b₂ b₄
    omega
  · have hset : ({b₁, b₂, b₃, b₂} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset] at hcard
    have := card_triple_le b₁ b₂ b₃
    omega
  · have hset : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset] at hcard
    have := card_triple_le b₁ b₂ b₃
    omega

private lemma quad_sum {Q : Finset ℝ²} {b₁ b₂ b₃ b₄ : ℝ²}
    (hcard : Q.card = 4) (hQ : Q = {b₁, b₂, b₃, b₄}) :
    (∑ q ∈ Q, q 0) = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 ∧
    (∑ q ∈ Q, q 1) = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := quad_distinct hcard hQ
  refine ⟨?_, ?_⟩ <;>
  · rw [hQ, Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    ring

private lemma not_eq_center_of_gp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b₁ b₂ b₃ : ℝ²} (ha : a ∈ X) (hb₁ : b₁ ∈ X) (hb₂ : b₂ ∈ X) (hb₃ : b₃ ∈ X)
    (ha1 : a ≠ b₁) (ha2 : a ≠ b₂) (ha3 : a ≠ b₃)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    {r : ℝ} {O : ℝ²}
    (da : dist a O = r) (d1 : dist b₁ O = r) (d2 : dist b₂ O = r) (d3 : dist b₃ O = r) :
    False := by
  let T : Finset ℝ² := {a, b₁, b₂, b₃}
  have hTsub : (T : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro p hp
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simp [ha1, ha2, ha3]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hTncard : (T : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset, hTcard]
  have hTcosph : Cospherical (T : Set ℝ²) := by
    refine ⟨O, r, fun p hp => ?_⟩
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  exact gp.2 (T : Set ℝ²) hTsub hTncard hTcosph

private lemma rhombus_diag_vec {x₁ y₁ x₂ y₂ dx dy det wx wy : ℝ}
    (e1 : 2 * (x₁ * dx + y₁ * dy) = dx ^ 2 + dy ^ 2)
    (e2 : 2 * (x₂ * dx + y₂ * dy) = dx ^ 2 + dy ^ 2)
    (e3 : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2)
    (hdxdy : dx ^ 2 + dy ^ 2 ≠ 0)
    (hx12 : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≠ 0)
    (hwx_def : wx = x₁ + x₂ - dx)
    (hwy_def : wy = y₁ + y₂ - dy)
    (hdet_def : det = dx * (y₁ - y₂) - dy * (x₁ - x₂)) :
    wx = 0 ∧ wy = 0 := by
  have hwd : wx * dx + wy * dy = 0 := by
    rw [hwx_def, hwy_def]
    linear_combination (e1 + e2) / 2
  have hd_orth : dx * (x₁ - x₂) + dy * (y₁ - y₂) = 0 := by
    linear_combination (e1 - e2) / 2
  have hwo : wx * (x₁ - x₂) + wy * (y₁ - y₂) = 0 := by
    rw [hwx_def, hwy_def]
    linear_combination e3 - hd_orth
  have hdet_sq : det ^ 2 = (dx ^ 2 + dy ^ 2) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    have hid : (dx * (y₁ - y₂) - dy * (x₁ - x₂)) ^ 2 =
        (dx ^ 2 + dy ^ 2) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) -
        (dx * (x₁ - x₂) + dy * (y₁ - y₂)) ^ 2 := by ring
    rw [hdet_def, hid, hd_orth]
    ring
  have hdet_ne : det ≠ 0 := by
    intro h0
    have hsq0 : det ^ 2 = 0 := by rw [h0]; norm_num
    rw [hdet_sq] at hsq0
    exact (mul_ne_zero hdxdy hx12) hsq0
  have hwx_det : wx * det = 0 := by
    rw [hdet_def]
    linear_combination (y₁ - y₂) * hwd - dy * hwo
  have hwy_det : wy * det = 0 := by
    rw [hdet_def]
    linear_combination dx * hwo - (x₁ - x₂) * hwd
  exact ⟨(mul_eq_zero.mp hwx_det).resolve_right hdet_ne,
    (mul_eq_zero.mp hwy_det).resolve_right hdet_ne⟩

private lemma rhombus_diag_alg {a0 a1 b0 b1 o10 o11 o20 o21 : ℝ}
    (hab : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 ≠ 0)
    (hO : (o10 - o20) ^ 2 + (o11 - o21) ^ 2 ≠ 0)
    (h1sq : (b0 - o10) ^ 2 + (b1 - o11) ^ 2 = (a0 - o10) ^ 2 + (a1 - o11) ^ 2)
    (h2sq : (b0 - o20) ^ 2 + (b1 - o21) ^ 2 = (a0 - o20) ^ 2 + (a1 - o21) ^ 2)
    (h3sq : (a0 - o10) ^ 2 + (a1 - o11) ^ 2 = (a0 - o20) ^ 2 + (a1 - o21) ^ 2) :
    o10 + o20 = a0 + b0 ∧ o11 + o21 = a1 + b1 := by
  have e1 : 2 * ((o10 - a0) * (b0 - a0) + (o11 - a1) * (b1 - a1)) =
      (b0 - a0) ^ 2 + (b1 - a1) ^ 2 := by
    linear_combination -h1sq
  have e2 : 2 * ((o20 - a0) * (b0 - a0) + (o21 - a1) * (b1 - a1)) =
      (b0 - a0) ^ 2 + (b1 - a1) ^ 2 := by
    linear_combination -h2sq
  have e3 : (o10 - a0) ^ 2 + (o11 - a1) ^ 2 = (o20 - a0) ^ 2 + (o21 - a1) ^ 2 := by
    linear_combination h3sq
  have hx12 : ((o10 - a0) - (o20 - a0)) ^ 2 + ((o11 - a1) - (o21 - a1)) ^ 2 ≠ 0 := by
    convert hO using 2 <;> ring
  obtain ⟨hwx, hwy⟩ := rhombus_diag_vec e1 e2 e3 hab hx12 rfl rfl rfl
  exact ⟨by linarith only [hwx], by linarith only [hwy]⟩

private lemma rhombus_diag {a b O₁ O₂ : ℝ²} {r : ℝ}
    (hab : a ≠ b) (hO : O₁ ≠ O₂)
    (da1 : dist a O₁ = r) (db1 : dist b O₁ = r)
    (da2 : dist a O₂ = r) (db2 : dist b O₂ = r) :
    O₁ 0 + O₂ 0 = a 0 + b 0 ∧ O₁ 1 + O₂ 1 = a 1 + b 1 := by
  have h1sq : (b 0 - O₁ 0) ^ 2 + (b 1 - O₁ 1) ^ 2 = (a 0 - O₁ 0) ^ 2 + (a 1 - O₁ 1) ^ 2 := by
    rw [← dist_sq_eq, ← dist_sq_eq, da1, db1]
  have h2sq : (b 0 - O₂ 0) ^ 2 + (b 1 - O₂ 1) ^ 2 = (a 0 - O₂ 0) ^ 2 + (a 1 - O₂ 1) ^ 2 := by
    rw [← dist_sq_eq, ← dist_sq_eq, da2, db2]
  have h3sq : (a 0 - O₁ 0) ^ 2 + (a 1 - O₁ 1) ^ 2 = (a 0 - O₂ 0) ^ 2 + (a 1 - O₂ 1) ^ 2 := by
    rw [← dist_sq_eq, ← dist_sq_eq, da1, da2]
  exact rhombus_diag_alg (ne_sq_sum_ne_zero hab.symm) (ne_sq_sum_ne_zero hO) h1sq h2sq h3sq

private lemma det_ne_zero_of_nontrilinear_aux {α β γ x1 y1 x2 y2 x3 y3 : ℝ}
    (hα : α = y1 - y3) (hβ : β = -(x1 - x3)) (hγ : γ = (x1 - x3) * y1 - (y1 - y3) * x1)
    (hdet : (x1 - x3) * (y2 - y1) - (y1 - y3) * (x2 - x1) = 0)
    (hne : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 ≠ 0) :
    α ^ 2 + β ^ 2 ≠ 0 ∧
      α * x1 + β * y1 + γ = 0 ∧
      α * x2 + β * y2 + γ = 0 ∧
      α * x3 + β * y3 + γ = 0 := by
  subst hα; subst hβ; subst hγ
  refine ⟨?_, by ring, ?_, by ring⟩
  · convert hne using 1; ring
  · linear_combination -hdet

private lemma det_ne_zero_of_nontrilinear {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {b₁ b₂ b₃ : ℝ²} (hb1 : b₁ ∈ X) (hb2 : b₂ ∈ X) (hb3 : b₃ ∈ X)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    (b₁ 0 - b₃ 0) * (b₂ 1 - b₁ 1) - (b₁ 1 - b₃ 1) * (b₂ 0 - b₁ 0) ≠ 0 := by
  intro hdet
  have hne := ne_sq_sum_ne_zero h13
  obtain ⟨hnz, hz1, hz2, hz3⟩ :=
    det_ne_zero_of_nontrilinear_aux rfl rfl rfl hdet hne
  have hline := collinear_le_two hNT hnz (γ := (b₁ 0 - b₃ 0) * b₁ 1 - (b₁ 1 - b₃ 1) * b₁ 0)
  have hsub : ({b₁, b₂, b₃} : Finset ℝ²) ⊆ X.filter (fun z : ℝ² =>
      (b₁ 1 - b₃ 1) * z 0 + -(b₁ 0 - b₃ 0) * z 1 +
        ((b₁ 0 - b₃ 0) * b₁ 1 - (b₁ 1 - b₃ 1) * b₁ 0) = 0) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hb1, hz1⟩
    · exact Finset.mem_filter.mpr ⟨hb2, hz2⟩
    · exact Finset.mem_filter.mpr ⟨hb3, hz3⟩
  have h3le2 : ({b₁, b₂, b₃} : Finset ℝ²).card ≤ 2 := (Finset.card_le_card hsub).trans hline
  have hcard3 : ({b₁, b₂, b₃} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  omega

private lemma conic_algebra_reduced
    {u₀ u₁ v₀ v₁ w₀ w₁ s₁x s₁y s₂x s₂y e₁x e₁y e₂x e₂y Δ we₁ we₂ : ℝ}
    (he1x : e₁x = u₀ + v₀) (he1y : e₁y = u₁ + v₁)
    (he2x : e₂x = u₀ - v₀) (he2y : e₂y = u₁ - v₁)
    (hsx : s₁x + s₂x = -2 * w₀) (hsy : s₁y + s₂y = -2 * w₁)
    (hs1 : s₁x * e₁x + s₁y * e₁y = 0)
    (hs2 : s₂x * e₂x + s₂y * e₂y = 0)
    (hdiff : (s₁x ^ 2 + s₁y ^ 2) - (s₂x ^ 2 + s₂y ^ 2) = -4 * (u₀ * v₀ + u₁ * v₁))
    (hΔ : Δ = e₁x * e₂y - e₁y * e₂x)
    (hwe1 : we₁ = w₀ * e₁x + w₁ * e₁y)
    (hwe2 : we₂ = w₀ * e₂x + w₁ * e₂y)
    (hΔne : Δ ≠ 0) :
    (2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
      ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁) =
      2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁) := by
  have hcram1x : Δ * s₁x = 2 * e₁y * we₂ := by
    rw [hΔ, hwe2]
    linear_combination e₂y * hs1 + e₁y * hs2 - e₁y * (e₂x * hsx + e₂y * hsy)
  have hcram1y : Δ * s₁y = -2 * e₁x * we₂ := by
    rw [hΔ, hwe2]
    linear_combination -e₂x * hs1 - e₁x * hs2 + e₁x * (e₂x * hsx + e₂y * hsy)
  have hcram2x : Δ * s₂x = -2 * e₂y * we₁ := by
    rw [hΔ, hwe1]
    linear_combination -e₂y * hs1 - e₁y * hs2 + e₂y * (e₁x * hsx + e₁y * hsy)
  have hcram2y : Δ * s₂y = 2 * e₂x * we₁ := by
    rw [hΔ, hwe1]
    linear_combination e₂x * hs1 + e₁x * hs2 - e₂x * (e₁x * hsx + e₁y * hsy)
  have hsq1 : Δ ^ 2 * (s₁x ^ 2 + s₁y ^ 2) = 4 * we₂ ^ 2 * (e₁x ^ 2 + e₁y ^ 2) := by
    linear_combination (Δ * s₁x + 2 * e₁y * we₂) * hcram1x + (Δ * s₁y - 2 * e₁x * we₂) * hcram1y
  have hsq2 : Δ ^ 2 * (s₂x ^ 2 + s₂y ^ 2) = 4 * we₁ ^ 2 * (e₂x ^ 2 + e₂y ^ 2) := by
    linear_combination (Δ * s₂x - 2 * e₂y * we₁) * hcram2x + (Δ * s₂y + 2 * e₂x * we₁) * hcram2y
  have hmain_mul : 4 * (we₂ ^ 2 * (e₁x ^ 2 + e₁y ^ 2) - we₁ ^ 2 * (e₂x ^ 2 + e₂y ^ 2)) =
      Δ ^ 2 * (-4 * (u₀ * v₀ + u₁ * v₁)) := by
    rw [← hdiff]
    linear_combination -hsq1 + hsq2
  have hlhs_id : we₂ ^ 2 * (e₁x ^ 2 + e₁y ^ 2) - we₁ ^ 2 * (e₂x ^ 2 + e₂y ^ 2) =
      Δ * ((2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
        ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁)) := by
    rw [hΔ, hwe1, hwe2, he1x, he1y, he2x, he2y]; ring
  have hrhs_id : -Δ ^ 2 * (u₀ * v₀ + u₁ * v₁) =
      Δ * (2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁)) := by
    have hΔuv : Δ = -2 * (u₀ * v₁ - u₁ * v₀) := by rw [hΔ, he1x, he1y, he2x, he2y]; ring
    rw [hΔuv]; ring
  have hfac : 4 * Δ * ((2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
      ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁) -
      2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁)) = 0 := by
    linear_combination hmain_mul - 4 * hlhs_id + 4 * hrhs_id
  have hne4Δ : (4 : ℝ) * Δ ≠ 0 := mul_ne_zero (by norm_num) hΔne
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne4Δ)

private lemma conic_algebra_core {u₀ u₁ v₀ v₁ w₀ w₁ q₁x q₁y q₂x q₂y q₃x q₃y q₄x q₄y : ℝ}
    (hq13x : q₁x - q₃x = u₀ + v₀)
    (hq13y : q₁y - q₃y = u₁ + v₁)
    (hq42x : q₄x - q₂x = u₀ - v₀)
    (hq42y : q₄y - q₂y = u₁ - v₁)
    (hsumx : (q₁x + q₃x) + (q₂x + q₄x) = -2 * w₀)
    (hsumy : (q₁y + q₃y) + (q₂y + q₄y) = -2 * w₁)
    (h13_sq : q₁x ^ 2 + q₁y ^ 2 = q₃x ^ 2 + q₃y ^ 2)
    (h42_sq : q₄x ^ 2 + q₄y ^ 2 = q₂x ^ 2 + q₂y ^ 2)
    (h12_sq : q₁x ^ 2 + q₁y ^ 2 = q₂x ^ 2 + q₂y ^ 2)
    (huv_ne : u₀ * v₁ - u₁ * v₀ ≠ 0) :
    (2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
      ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁) =
      2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁) := by
  have hs1 : (q₁x + q₃x) * (u₀ + v₀) + (q₁y + q₃y) * (u₁ + v₁) = 0 := by
    rw [← hq13x, ← hq13y]
    linear_combination h13_sq
  have hs2 : (q₂x + q₄x) * (u₀ - v₀) + (q₂y + q₄y) * (u₁ - v₁) = 0 := by
    rw [← hq42x, ← hq42y]
    linear_combination h42_sq
  have h2q1x : 2 * q₁x = (q₁x + q₃x) + (u₀ + v₀) := by linarith only [hq13x]
  have h2q1y : 2 * q₁y = (q₁y + q₃y) + (u₁ + v₁) := by linarith only [hq13y]
  have h2q2x : 2 * q₂x = (q₂x + q₄x) - (u₀ - v₀) := by linarith only [hq42x]
  have h2q2y : 2 * q₂y = (q₂y + q₄y) - (u₁ - v₁) := by linarith only [hq42y]
  have h4sq : ((q₁x + q₃x) + (u₀ + v₀)) ^ 2 + ((q₁y + q₃y) + (u₁ + v₁)) ^ 2 =
      ((q₂x + q₄x) - (u₀ - v₀)) ^ 2 + ((q₂y + q₄y) - (u₁ - v₁)) ^ 2 := by
    rw [← h2q1x, ← h2q1y, ← h2q2x, ← h2q2y]
    linear_combination 4 * h12_sq
  have hdiff : ((q₁x + q₃x) ^ 2 + (q₁y + q₃y) ^ 2) - ((q₂x + q₄x) ^ 2 + (q₂y + q₄y) ^ 2) =
      -4 * (u₀ * v₀ + u₁ * v₁) := by
    linear_combination h4sq - 2 * hs1 - 2 * hs2
  have hΔne : (u₀ + v₀) * (u₁ - v₁) - (u₁ + v₁) * (u₀ - v₀) ≠ 0 := by
    have hΔeq : (u₀ + v₀) * (u₁ - v₁) - (u₁ + v₁) * (u₀ - v₀) = -2 * (u₀ * v₁ - u₁ * v₀) := by
      ring
    rw [hΔeq]
    exact mul_ne_zero (by norm_num) huv_ne
  exact conic_algebra_reduced rfl rfl rfl rfl hsumx hsumy hs1 hs2 hdiff rfl rfl rfl hΔne

private lemma conic_algebra_from_pts
    {a0 a1 b10 b11 b20 b21 b30 b31 b40 b41 o10 o11 o20 o21 o30 o31 o40 o41 : ℝ}
    (h41x : o40 + o10 = a0 + b10) (h41y : o41 + o11 = a1 + b11)
    (h12x : o10 + o20 = a0 + b20) (h12y : o11 + o21 = a1 + b21)
    (h23x : o20 + o30 = a0 + b30) (h23y : o21 + o31 = a1 + b31)
    (h34x : o30 + o40 = a0 + b40) (h34y : o31 + o41 = a1 + b41)
    (h13sq : (a0 - o10) ^ 2 + (a1 - o11) ^ 2 = (a0 - o30) ^ 2 + (a1 - o31) ^ 2)
    (h42sq : (a0 - o40) ^ 2 + (a1 - o41) ^ 2 = (a0 - o20) ^ 2 + (a1 - o21) ^ 2)
    (h12sq : (a0 - o10) ^ 2 + (a1 - o11) ^ 2 = (a0 - o20) ^ 2 + (a1 - o21) ^ 2)
    (hdet : (b10 - b30) * (b21 - b11) - (b11 - b31) * (b20 - b10) ≠ 0) :
    (b10 + b30 = b20 + b40 ∧ b11 + b31 = b21 + b41) ∧
    (let M₀ := b10 + b20 + b30 + b40
     let M₁ := b11 + b21 + b31 + b41
     let u₀ := 4 * b10 - M₀
     let u₁ := 4 * b11 - M₁
     let v₀ := 4 * b20 - M₀
     let v₁ := 4 * b21 - M₁
     let w₀ := 4 * a0 - M₀
     let w₁ := 4 * a1 - M₁
     (2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
       ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁) =
       2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁)) := by
  have hpara0 : b10 + b30 = b20 + b40 := by linarith only [h41x, h12x, h23x, h34x]
  have hpara1 : b11 + b31 = b21 + b41 := by linarith only [h41y, h12y, h23y, h34y]
  refine ⟨⟨hpara0, hpara1⟩, ?_⟩
  dsimp only
  refine conic_algebra_core
    (q₁x := 4 * (o10 - a0)) (q₁y := 4 * (o11 - a1))
    (q₂x := 4 * (o20 - a0)) (q₂y := 4 * (o21 - a1))
    (q₃x := 4 * (o30 - a0)) (q₃y := 4 * (o31 - a1))
    (q₄x := 4 * (o40 - a0)) (q₄y := 4 * (o41 - a1))
    (by linarith only [h41x, h12x, h23x, h34x])
    (by linarith only [h41y, h12y, h23y, h34y])
    (by linarith only [h41x, h12x])
    (by linarith only [h41y, h12y])
    (by linarith only [h41x, h12x, h23x, h34x])
    (by linarith only [h41y, h12y, h23y, h34y])
    (by linear_combination 16 * h13sq)
    (by linear_combination 16 * h42sq)
    (by linear_combination 16 * h12sq)
    ?_
  have hb40 : b40 = b10 + b30 - b20 := by linarith only [hpara0]
  have hb41 : b41 = b11 + b31 - b21 := by linarith only [hpara1]
  rw [hb40, hb41]
  have huv_eq :
      (4 * b10 - (b10 + b20 + b30 + (b10 + b30 - b20))) *
        (4 * b21 - (b11 + b21 + b31 + (b11 + b31 - b21))) -
      (4 * b11 - (b11 + b21 + b31 + (b11 + b31 - b21))) *
        (4 * b20 - (b10 + b20 + b30 + (b10 + b30 - b20))) =
      8 * ((b10 - b30) * (b21 - b11) - (b11 - b31) * (b20 - b10)) := by
    ring
  rw [huv_eq]
  exact mul_ne_zero (by norm_num) hdet

private lemma apex_parallelogram_and_conic {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hcard : Q.card = 4)
    {a b₁ b₂ b₃ b₄ : ℝ²} (haX : a ∈ X) (haQ : a ∉ Q) (hQ : Q = {b₁, b₂, b₃, b₄})
    {r : ℝ}
    (hc1 : OnCircleOfRadius {a, b₁, b₂} r) (hc2 : OnCircleOfRadius {a, b₂, b₃} r)
    (hc3 : OnCircleOfRadius {a, b₃, b₄} r) (hc4 : OnCircleOfRadius {a, b₄, b₁} r) :
    (b₁ 0 + b₃ 0 = b₂ 0 + b₄ 0 ∧ b₁ 1 + b₃ 1 = b₂ 1 + b₄ 1) ∧
    (let M₀ := b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0
     let M₁ := b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1
     let u₀ := 4 * b₁ 0 - M₀
     let u₁ := 4 * b₁ 1 - M₁
     let v₀ := 4 * b₂ 0 - M₀
     let v₁ := 4 * b₂ 1 - M₁
     let w₀ := 4 * a 0 - M₀
     let w₁ := 4 * a 1 - M₁
     (2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
       ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁) =
       2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁)) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := quad_distinct hcard hQ
  have hb1X : b₁ ∈ X := hQX (by rw [hQ]; simp)
  have hb2X : b₂ ∈ X := hQX (by rw [hQ]; simp)
  have hb3X : b₃ ∈ X := hQX (by rw [hQ]; simp)
  have hb4X : b₄ ∈ X := hQX (by rw [hQ]; simp)
  have ha1 : a ≠ b₁ := fun h => haQ (by rw [hQ, h]; simp)
  have ha2 : a ≠ b₂ := fun h => haQ (by rw [hQ, h]; simp)
  have ha3 : a ≠ b₃ := fun h => haQ (by rw [hQ, h]; simp)
  have ha4 : a ≠ b₄ := fun h => haQ (by rw [hQ, h]; simp)
  rcases hc1 with ⟨O₁, hO1⟩
  rcases hc2 with ⟨O₂, hO2⟩
  rcases hc3 with ⟨O₃, hO3⟩
  rcases hc4 with ⟨O₄, hO4⟩
  have d1a : dist a O₁ = r := hO1 a (by simp)
  have d11 : dist b₁ O₁ = r := hO1 b₁ (by simp)
  have d12 : dist b₂ O₁ = r := hO1 b₂ (by simp)
  have d2a : dist a O₂ = r := hO2 a (by simp)
  have d22 : dist b₂ O₂ = r := hO2 b₂ (by simp)
  have d23 : dist b₃ O₂ = r := hO2 b₃ (by simp)
  have d3a : dist a O₃ = r := hO3 a (by simp)
  have d33 : dist b₃ O₃ = r := hO3 b₃ (by simp)
  have d34 : dist b₄ O₃ = r := hO3 b₄ (by simp)
  have d4a : dist a O₄ = r := hO4 a (by simp)
  have d44 : dist b₄ O₄ = r := hO4 b₄ (by simp)
  have d41 : dist b₁ O₄ = r := hO4 b₁ (by simp)
  have hne41 : O₄ ≠ O₁ := fun h => by
    subst h
    exact not_eq_center_of_gp gp haX hb4X hb1X hb2X ha4 ha1 ha2 h14.symm h24.symm h12 d4a d44 d11 d12
  have hne12 : O₁ ≠ O₂ := fun h => by
    subst h
    exact not_eq_center_of_gp gp haX hb1X hb2X hb3X ha1 ha2 ha3 h12 h13 h23 d1a d11 d12 d23
  have hne23 : O₂ ≠ O₃ := fun h => by
    subst h
    exact not_eq_center_of_gp gp haX hb2X hb3X hb4X ha2 ha3 ha4 h23 h24 h34 d2a d22 d23 d34
  have hne34 : O₃ ≠ O₄ := fun h => by
    subst h
    exact not_eq_center_of_gp gp haX hb3X hb4X hb1X ha3 ha4 ha1 h34 h13.symm h14.symm d3a d33 d34 d41
  obtain ⟨h41x, h41y⟩ := rhombus_diag ha1 hne41 d4a d41 d1a d11
  obtain ⟨h12x, h12y⟩ := rhombus_diag ha2 hne12 d1a d12 d2a d22
  obtain ⟨h23x, h23y⟩ := rhombus_diag ha3 hne23 d2a d23 d3a d33
  obtain ⟨h34x, h34y⟩ := rhombus_diag ha4 hne34 d3a d34 d4a d44
  have h13sq : (a 0 - O₁ 0) ^ 2 + (a 1 - O₁ 1) ^ 2 = (a 0 - O₃ 0) ^ 2 + (a 1 - O₃ 1) ^ 2 := by
    rw [← dist_sq_eq, ← dist_sq_eq, d1a, d3a]
  have h42sq : (a 0 - O₄ 0) ^ 2 + (a 1 - O₄ 1) ^ 2 = (a 0 - O₂ 0) ^ 2 + (a 1 - O₂ 1) ^ 2 := by
    rw [← dist_sq_eq, ← dist_sq_eq, d4a, d2a]
  have h12sq : (a 0 - O₁ 0) ^ 2 + (a 1 - O₁ 1) ^ 2 = (a 0 - O₂ 0) ^ 2 + (a 1 - O₂ 1) ^ 2 := by
    rw [← dist_sq_eq, ← dist_sq_eq, d1a, d2a]
  have hdet := det_ne_zero_of_nontrilinear gp.1 hb1X hb2X hb3X h12 h13 h23
  exact conic_algebra_from_pts h41x h41y h12x h12y h23x h23y h34x h34y h13sq h42sq h12sq hdet

private lemma conic_of_signed_swap {u₀ u₁ v₀ v₁ u₀' u₁' v₀' v₁' w₀ w₁ : ℝ}
    (hcase : (u₀' = u₀ ∧ u₁' = u₁ ∧ v₀' = v₀ ∧ v₁' = v₁) ∨
      (u₀' = u₀ ∧ u₁' = u₁ ∧ v₀' = -v₀ ∧ v₁' = -v₁) ∨
      (u₀' = -u₀ ∧ u₁' = -u₁ ∧ v₀' = v₀ ∧ v₁' = v₁) ∨
      (u₀' = -u₀ ∧ u₁' = -u₁ ∧ v₀' = -v₀ ∧ v₁' = -v₁) ∨
      (u₀' = v₀ ∧ u₁' = v₁ ∧ v₀' = u₀ ∧ v₁' = u₁) ∨
      (u₀' = v₀ ∧ u₁' = v₁ ∧ v₀' = -u₀ ∧ v₁' = -u₁) ∨
      (u₀' = -v₀ ∧ u₁' = -v₁ ∧ v₀' = u₀ ∧ v₁' = u₁) ∨
      (u₀' = -v₀ ∧ u₁' = -v₁ ∧ v₀' = -u₀ ∧ v₁' = -u₁))
    (h : (2 * (v₀' * v₁' - u₀' * u₁')) * (w₀ ^ 2 - w₁ ^ 2) +
      ((u₀' ^ 2 - u₁' ^ 2) - (v₀' ^ 2 - v₁' ^ 2)) * (2 * w₀ * w₁) =
      2 * (u₀' * v₁' - u₁' * v₀') * (u₀' * v₀' + u₁' * v₁')) :
    (2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
      ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁) =
      2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁) := by
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · linear_combination h
  · linear_combination h
  · linear_combination h
  · linear_combination h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h

private lemma conic_nd_alg {u₀ u₁ v₀ v₁ d14x d14y d12x d12y : ℝ}
    (h14nz : d14x ^ 2 + d14y ^ 2 ≠ 0) (h12nz : d12x ^ 2 + d12y ^ 2 ≠ 0)
    (hp0 : u₀ + v₀ = 4 * d14x) (hp1 : u₁ + v₁ = 4 * d14y)
    (hm0 : u₀ - v₀ = 4 * d12x) (hm1 : u₁ - v₁ = 4 * d12y) :
    (2 * (v₀ * v₁ - u₀ * u₁)) ^ 2 + ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) ^ 2 ≠ 0 := by
  have hAB : (2 * (v₀ * v₁ - u₀ * u₁)) ^ 2 + ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) ^ 2 =
      ((u₀ + v₀) ^ 2 + (u₁ + v₁) ^ 2) * ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) := by
    ring
  have huv_p : (u₀ + v₀) ^ 2 + (u₁ + v₁) ^ 2 ≠ 0 := by
    rw [hp0, hp1]
    have h16 : (4 * d14x) ^ 2 + (4 * d14y) ^ 2 = 16 * (d14x ^ 2 + d14y ^ 2) := by ring
    rw [h16]
    exact mul_ne_zero (by norm_num) h14nz
  have huv_m : (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 ≠ 0 := by
    rw [hm0, hm1]
    have h16 : (4 * d12x) ^ 2 + (4 * d12y) ^ 2 = 16 * (d12x ^ 2 + d12y ^ 2) := by ring
    rw [h16]
    exact mul_ne_zero (by norm_num) h12nz
  rw [hAB]
  exact mul_ne_zero huv_p huv_m

private lemma quad_on_conic_alg {u₀ u₁ v₀ v₁ w₀ w₁ : ℝ}
    (h : (w₀ = u₀ ∧ w₁ = u₁) ∨ (w₀ = v₀ ∧ w₁ = v₁) ∨
         (w₀ = -u₀ ∧ w₁ = -u₁) ∨ (w₀ = -v₀ ∧ w₁ = -v₁)) :
    (2 * (v₀ * v₁ - u₀ * u₁)) * (w₀ ^ 2 - w₁ ^ 2) +
      ((u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)) * (2 * w₀ * w₁) =
      2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

set_option maxHeartbeats 1200000 in
private lemma apex_on_conic {X Q : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hQX : Q ⊆ X) (hQcard : Q.card = 4)
    {b₁ b₂ b₃ b₄ : ℝ²} (hQ : Q = {b₁, b₂, b₃, b₄})
    (hpara0 : b₁ 0 + b₃ 0 = b₂ 0 + b₄ 0) (hpara1 : b₁ 1 + b₃ 1 = b₂ 1 + b₄ 1)
    {M₀ M₁ : ℝ} (hM0 : M₀ = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0) (hM1 : M₁ = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1)
    {x : ℝ²} (hxX : x ∈ X) (hxnotQ : x ∉ Q)
    {rx : ℝ} {c₁ c₂ c₃ c₄ : ℝ²} (hQc : Q = {c₁, c₂, c₃, c₄})
    (hxc1 : OnCircleOfRadius {x, c₁, c₂} rx) (hxc2 : OnCircleOfRadius {x, c₂, c₃} rx)
    (hxc3 : OnCircleOfRadius {x, c₃, c₄} rx) (hxc4 : OnCircleOfRadius {x, c₄, c₁} rx) :
    (2 * ((4 * b₂ 0 - M₀) * (4 * b₂ 1 - M₁) - (4 * b₁ 0 - M₀) * (4 * b₁ 1 - M₁))) *
      ((4 * x 0 - M₀) ^ 2 - (4 * x 1 - M₁) ^ 2) +
    (((4 * b₁ 0 - M₀) ^ 2 - (4 * b₁ 1 - M₁) ^ 2) -
      ((4 * b₂ 0 - M₀) ^ 2 - (4 * b₂ 1 - M₁) ^ 2)) *
      (2 * (4 * x 0 - M₀) * (4 * x 1 - M₁)) =
    2 * ((4 * b₁ 0 - M₀) * (4 * b₂ 1 - M₁) - (4 * b₁ 1 - M₁) * (4 * b₂ 0 - M₀)) *
      ((4 * b₁ 0 - M₀) * (4 * b₂ 0 - M₀) + (4 * b₁ 1 - M₁) * (4 * b₂ 1 - M₁)) := by
  obtain ⟨d12, _, _, d23, _, _⟩ := quad_distinct hQcard hQc
  obtain ⟨⟨hpc0, hpc1⟩, hconic_x⟩ :=
    apex_parallelogram_and_conic gp hQX hQcard hxX hxnotQ hQc hxc1 hxc2 hxc3 hxc4
  obtain ⟨hMsum0, hMsum1⟩ := quad_sum hQcard hQ
  obtain ⟨hcM0, hcM1⟩ := quad_sum hQcard hQc
  have hMeqc0 : c₁ 0 + c₂ 0 + c₃ 0 + c₄ 0 = M₀ := by rw [← hcM0, hMsum0, ← hM0]
  have hMeqc1 : c₁ 1 + c₂ 1 + c₃ 1 + c₄ 1 = M₁ := by rw [← hcM1, hMsum1, ← hM1]
  have h4b30 : 4 * b₃ 0 - M₀ = -(4 * b₁ 0 - M₀) := by linarith only [hM0, hpara0]
  have h4b31 : 4 * b₃ 1 - M₁ = -(4 * b₁ 1 - M₁) := by linarith only [hM1, hpara1]
  have h4b40 : 4 * b₄ 0 - M₀ = -(4 * b₂ 0 - M₀) := by linarith only [hM0, hpara0]
  have h4b41 : 4 * b₄ 1 - M₁ = -(4 * b₂ 1 - M₁) := by linarith only [hM1, hpara1]
  have hc13_0 : c₁ 0 + c₃ 0 = b₁ 0 + b₃ 0 := by linarith only [hpc0, hMeqc0, hM0, hpara0]
  have hc13_1 : c₁ 1 + c₃ 1 = b₁ 1 + b₃ 1 := by linarith only [hpc1, hMeqc1, hM1, hpara1]
  have hc1mem : c₁ ∈ Q := by rw [hQc]; simp
  have hc2mem : c₂ ∈ Q := by rw [hQc]; simp
  rw [hQ] at hc1mem hc2mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc1mem hc2mem
  have hconic_rewrite :
      (2 * ((4 * c₂ 0 - M₀) * (4 * c₂ 1 - M₁) - (4 * c₁ 0 - M₀) * (4 * c₁ 1 - M₁))) *
        ((4 * x 0 - M₀) ^ 2 - (4 * x 1 - M₁) ^ 2) +
      (((4 * c₁ 0 - M₀) ^ 2 - (4 * c₁ 1 - M₁) ^ 2) -
        ((4 * c₂ 0 - M₀) ^ 2 - (4 * c₂ 1 - M₁) ^ 2)) *
        (2 * (4 * x 0 - M₀) * (4 * x 1 - M₁)) =
      2 * ((4 * c₁ 0 - M₀) * (4 * c₂ 1 - M₁) - (4 * c₁ 1 - M₁) * (4 * c₂ 0 - M₀)) *
        ((4 * c₁ 0 - M₀) * (4 * c₂ 0 - M₀) + (4 * c₁ 1 - M₁) * (4 * c₂ 1 - M₁)) := by
    dsimp only at hconic_x
    rw [hMeqc0, hMeqc1] at hconic_x
    exact hconic_x
  refine conic_of_signed_swap
    (u₀ := 4 * b₁ 0 - M₀) (u₁ := 4 * b₁ 1 - M₁)
    (v₀ := 4 * b₂ 0 - M₀) (v₁ := 4 * b₂ 1 - M₁)
    (u₀' := 4 * c₁ 0 - M₀) (u₁' := 4 * c₁ 1 - M₁)
    (v₀' := 4 * c₂ 0 - M₀) (v₁' := 4 * c₂ 1 - M₁) ?_ hconic_rewrite
  rcases hc1mem with h1 | h1 | h1 | h1 <;>
    rcases hc2mem with h2 | h2 | h2 | h2
  · rw [h1, h2] at d12; exact absurd rfl d12
  · rw [h1, h2]; left; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [h1] at hc13_0 hc13_1
    exact absurd (ext2 (by rw [h2]; linarith only [hc13_0, hpara0])
      (by rw [h2]; linarith only [hc13_1, hpara1]) : c₃ = c₂) d23.symm
  · rw [h1, h2]; right; left; exact ⟨rfl, rfl, h4b40, h4b41⟩
  · rw [h1, h2]; right; right; right; right; left; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [h1, h2] at d12; exact absurd rfl d12
  · rw [h1, h2]; right; right; right; right; right; left; exact ⟨rfl, rfl, h4b30, h4b31⟩
  · rw [h1] at hc13_0 hc13_1
    exact absurd (ext2 (by rw [h2]; linarith only [hc13_0, hpara0])
      (by rw [h2]; linarith only [hc13_1, hpara1]) : c₃ = c₂) d23.symm
  · rw [h1] at hc13_0 hc13_1
    exact absurd (ext2 (by rw [h2]; linarith only [hc13_0, hpara0])
      (by rw [h2]; linarith only [hc13_1, hpara1]) : c₃ = c₂) d23.symm
  · rw [h1, h2]; right; right; left; exact ⟨h4b30, h4b31, rfl, rfl⟩
  · rw [h1, h2] at d12; exact absurd rfl d12
  · rw [h1, h2]; right; right; right; left; exact ⟨h4b30, h4b31, h4b40, h4b41⟩
  · rw [h1, h2]; right; right; right; right; right; right; left; exact ⟨h4b40, h4b41, rfl, rfl⟩
  · rw [h1] at hc13_0 hc13_1
    exact absurd (ext2 (by rw [h2]; linarith only [hc13_0, hpara0])
      (by rw [h2]; linarith only [hc13_1, hpara1]) : c₃ = c₂) d23.symm
  · rw [h1, h2]; right; right; right; right; right; right; right; exact ⟨h4b40, h4b41, h4b30, h4b31⟩
  · rw [h1, h2] at d12; exact absurd rfl d12

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1.H3 := by
  intro X gp
  dsimp only
  intro Q hQP
  obtain ⟨hQmem, hne_apex⟩ := Finset.mem_filter.mp hQP
  obtain ⟨hQX, hQcard⟩ := Finset.mem_powersetCard.mp hQmem
  obtain ⟨a₀, ha₀_mem⟩ := hne_apex
  obtain ⟨ha₀X, ha₀Q, r₀, b₁, b₂, b₃, b₄, hQ, hc1, hc2, hc3, hc4⟩ := Finset.mem_filter.mp ha₀_mem
  obtain ⟨h12, _, h14, _, _, _⟩ := quad_distinct hQcard hQ
  obtain ⟨⟨hpara0, hpara1⟩, _⟩ :=
    apex_parallelogram_and_conic gp hQX hQcard ha₀X ha₀Q hQ hc1 hc2 hc3 hc4
  let apexSet := X.filter (fun a => a ∉ Q ∧
    ∃ r : ℝ, ∃ c₁ c₂ c₃ c₄ : ℝ², Q = {c₁, c₂, c₃, c₄} ∧
      OnCircleOfRadius {a, c₁, c₂} r ∧ OnCircleOfRadius {a, c₂, c₃} r ∧
      OnCircleOfRadius {a, c₃, c₄} r ∧ OnCircleOfRadius {a, c₄, c₁} r)
  have hapex_sub : apexSet ⊆ X := Finset.filter_subset _ _
  have hapex_disj : Disjoint apexSet Q := by
    rw [Finset.disjoint_left]
    intro x hx
    exact (Finset.mem_filter.mp hx).2.1
  refine ⟨apexSet ∪ Q, Finset.union_subset hapex_sub hQX, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hapex_disj, hQcard]
  obtain ⟨M, hM0, hM1⟩ : ∃ M : ℝ²,
      M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 ∧ M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 :=
    ⟨!₂[b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0, b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1], rfl, rfl⟩
  let u₀ := 4 * b₁ 0 - M 0
  let u₁ := 4 * b₁ 1 - M 1
  let v₀ := 4 * b₂ 0 - M 0
  let v₁ := 4 * b₂ 1 - M 1
  let A := 2 * (v₀ * v₁ - u₀ * u₁)
  let B := (u₀ ^ 2 - u₁ ^ 2) - (v₀ ^ 2 - v₁ ^ 2)
  let C := 2 * (u₀ * v₁ - u₁ * v₀) * (u₀ * v₀ + u₁ * v₁)
  refine ⟨M, A, B, C, ?_, ?_⟩
  · exact conic_nd_alg (ne_sq_sum_ne_zero h14) (ne_sq_sum_ne_zero h12)
      (by dsimp [u₀, v₀]; linarith only [hM0, hpara0])
      (by dsimp [u₁, v₁]; linarith only [hM1, hpara1])
      (by dsimp [u₀, v₀]; linarith only)
      (by dsimp [u₁, v₁]; linarith only)
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxQ
    · obtain ⟨hxX, hxnotQ, rx, c₁, c₂, c₃, c₄, hQc, hxc1, hxc2, hxc3, hxc4⟩ :=
        Finset.mem_filter.mp hxA
      dsimp only [A, B, C, u₀, u₁, v₀, v₁]
      exact apex_on_conic gp hQX hQcard hQ hpara0 hpara1 hM0 hM1 hxX hxnotQ hQc hxc1 hxc2 hxc3 hxc4
    · dsimp only [A, B, C, u₀, u₁, v₀, v₁]
      refine quad_on_conic_alg ?_
      rw [hQ] at hxQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with rfl | rfl | rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; left
        exact ⟨by linarith only [hM0, hpara0], by linarith only [hM1, hpara1]⟩
      · right; right; right
        exact ⟨by linarith only [hM0, hpara0], by linarith only [hM1, hpara1]⟩
