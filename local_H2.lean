import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2

/-!
# Local work on the two-hub case of Erdős 827

Count incidences with a single fan and with the union of both fans. In
the latter count, triangles on the axis joining the hubs occur only once.
-/

open Finset EuclideanGeometry Erdos827 OMA.DenseMany
open OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2
open scoped Classical

noncomputable section

namespace LocalH2

def weight (k : ℕ) : ℕ :=
  13 * (k * k) + 10 * Nat.dist k (12 * ((k + 6) / 12))

/-- Sum an incidence charge restricted to the light vertices. -/
lemma pool {α : Type*} [DecidableEq α] (X : Finset α) (k z : α → ℕ)
    {a b : α} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (onlyTwo : ∀ x ∈ X, 13 ≤ k x → x = a ∨ x = b)
    (u v w : ℕ)
    (localCost : ∀ x ∈ X, x ≠ a → x ≠ b → k x ≤ 12 →
      v * weight (k x) + w * z x ≤ u * k x)
    (gain : u * (∑ x ∈ X, k x) < v * ∑ x ∈ X, weight (k x)) :
    w * (∑ x ∈ X, z x) + u * k a + u * k b <
      v * weight (k a) + w * z a + (v * weight (k b) + w * z b) := by
  have point (x) (hx : x ∈ X) :
      v * weight (k x) + w * z x + (if x = a then u * k a else 0) +
        (if x = b then u * k b else 0) ≤ u * k x +
        (if x = a then v * weight (k a) + w * z a else 0) +
        (if x = b then v * weight (k b) + w * z b else 0) := by
    by_cases xa : x = a
    · subst x
      simp only [if_true, if_neg ne]
      omega
    by_cases xb : x = b
    · subst x
      simp only [if_true, if_neg ne.symm]
      omega
    have low : k x ≤ 12 := by
      by_contra! h
      exact (onlyTwo x hx h).elim xa xb
    simpa only [if_neg xa, if_neg xb, add_zero] using localCost x hx xa xb low
  have h := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos ha, if_pos hb] at h
  omega

lemma pair_floor (m n : ℕ) (hm : 13 ≤ m) (hn : 13 ≤ n) (ord : n ≤ m)
    (gain : 468 * m + 180 * n < weight m + weight n + 288) :
    49 ≤ m + n := by
  by_contra! small
  have low : ∀ i : Fin 25, 13 ≤ i.val →
      weight i.val + 4032 ≤ 480 * i.val ∧ weight i.val + 3744 ≤ 468 * i.val := by
    decide
  have high : ∀ i : Fin 36, 24 ≤ i.val →
      weight i.val + 10944 ≤ 768 * i.val := by decide
  have aux : weight n + 4032 ≤ 480 * n := (low ⟨n, by omega⟩ hn).1
  by_cases s : m ≤ 24
  · have : weight m + 3744 ≤ 468 * m := (low ⟨m, by omega⟩ hm).2
    omega
  · have : weight m + 10944 ≤ 768 * m := high ⟨m, by omega⟩ (show 24 ≤ m by omega)
    omega

/-- A triangle touching both hubs contributes once to this count. -/
def fan (X : Finset ℝ²) (r : ℝ) (x : ℝ²) : Finset (Finset ℝ²) :=
  ((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r

def hits (U : Finset (Finset ℝ²)) (x : ℝ²) : ℕ := (U.filter (x ∈ ·)).card

variable {X : Finset ℝ²} {a b : ℝ²} {r : ℝ}

lemma two_hits (gp : InGeneralPosition (X : Set ℝ²)) (ha : a ∈ X) (hb : b ∈ X)
    (ne : a ≠ b) : hits (fan X r a) b ≤ 2 := by
  obtain ⟨c, track, edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have sub : ({a,b} : Finset ℝ²) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hb)
  have sz : ({a,b} : Finset ℝ²).card = 2 := card_pair ne
  refine le_trans (card_le_card ?_) (edge_fiber X _ c r sz (edges _ sub sz r))
  intro T hT
  simp only [fan,mem_filter] at hT
  obtain ⟨tx,t3⟩ := mem_powersetCard.mp hT.1.1.1
  simp only [mem_filter,insert_subset_iff,singleton_subset_iff]
  exact ⟨⟨hT.1.1.1,hT.1.1.2,hT.2⟩,(track T tx t3 r).mpr hT.1.2⟩

lemma count_hits {U : Finset (Finset ℝ²)} (sub : U ⊆ X.powersetCard 3) :
    ∑ x ∈ X, hits U x = 3 * U.card := by
  unfold hits
  rw [exchange X U (fun x T => x ∈ T)]
  have each (T) (ht : T ∈ U) : (X.filter (· ∈ T)).card = 3 := by
    obtain ⟨tx,t3⟩ := mem_powersetCard.mp (sub ht)
    rw [← t3]
    congr 1
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨tx h,h⟩⟩
  rw [sum_congr rfl each, sum_const, Nat.nsmul_eq_mul, mul_comm]

lemma fan_sub (X : Finset ℝ²) (r : ℝ) (a : ℝ²) : fan X r a ⊆ X.powersetCard 3 :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

lemma hits_le {U : Finset (Finset ℝ²)} (sub : U ⊆ fan X r a ∪ fan X r b) (x : ℝ²) :
    hits U x ≤ (fan X r x).card := by
  apply card_le_card
  intro T hT
  obtain ⟨hu,hx⟩ := mem_filter.mp hT
  rcases mem_union.mp (sub hu) with h | h <;>
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨fan_sub _ _ _ h,hx⟩,(mem_filter.mp h).2⟩

lemma cap (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) : (fan X r a).card ≤ 36 := by
  have total := count_hits (fan_sub X r a)
  have h (x) (hx : x ∈ X) :
      hits (fan X r a) x ≤ 2 + (if x = a then (fan X r a).card - 2 else 0) := by
    by_cases e : x = a
    · subst x
      have : hits (fan X r a) a ≤ (fan X r a).card := card_filter_le _ _
      rw [if_pos rfl]
      omega
    simpa only [if_neg e,add_zero] using two_hits (r := r) gp ha hx (Ne.symm e)
  have sum := sum_le_sum h
  rw [total,sum_add_distrib,sum_const,smul_eq_mul,size,sum_ite_eq',if_pos ha] at sum
  omega

abbrev deg (X : Finset ℝ²) (r : ℝ) (x : ℝ²) := (fan X r x).card

def positive (X : Finset ℝ²) (r : ℝ) (D : ℕ) : Prop :=
  (4196711 + 249 * D) * (∑ x ∈ X, deg X r x) <
    23310 * ∑ x ∈ X, weight (deg X r x)

variable {D : ℕ}

lemma scale_gain (gain : positive X r D) {u v : ℕ} (hv : 0 < v)
    (h : 23310 * u ≤ v * (4196711 + 249 * D)) :
    u * (∑ x ∈ X, deg X r x) < v * ∑ x ∈ X, weight (deg X r x) := by
  apply (Nat.mul_lt_mul_left (by decide : 0 < 23310)).mp
  rw [← mul_assoc, mul_left_comm 23310 v]
  refine (Nat.mul_le_mul_right _ h).trans_lt ?_
  rw [mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left gain hv

lemma single_price (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (gain : positive X r D)
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) :
    468 * deg X r a + 180 * deg X r b <
      weight (deg X r a) + weight (deg X r b) + 288 := by
  have localCost (x) (hx : x ∈ X) (xa : x ≠ a) (_ : x ≠ b) (h : deg X r x ≤ 12) :
      1 * weight (deg X r x) + 144 * hits (fan X r a) x ≤ 180 * deg X r x := by
    have sub : fan X r a ⊆ fan X r a ∪ fan X r b := subset_union_left
    have aux := CircumradiusProfile.charge _ 0 _ (show deg X r x ≤ 36 by omega)
      (Or.inr ⟨rfl,h,two_hits (r := r) gp ha hx xa.symm,hits_le sub x⟩)
    rw [one_mul]
    unfold weight
    rw [add_right_comm]
    simpa only [mul_zero,add_zero] using aux
  have bound := pool X (deg X r) (hits (fan X r a)) ha hb ne two 180 1 144 localCost
    (scale_gain gain (by decide) (by omega))
  rw [count_hits (fan_sub X r a)] at bound
  have ha' : hits (fan X r a) a ≤ deg X r a := card_filter_le _ _
  have hb' := two_hits (r := r) gp ha hb ne
  change 144 * (3 * deg X r a) + _ + _ < _ at bound
  omega

theorem large_pair (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b)
    (gain : positive X r D)
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) :
    49 ≤ deg X r a + deg X r b := by
  rcases le_total (deg X r b) (deg X r a) with h | h
  · exact pair_floor _ _ da db h (single_price gp ha hb ne gain two)
  · rw [add_comm]
    exact pair_floor _ _ db da h (single_price gp hb ha ne.symm gain fun x hx k => (two x hx k).symm)

/-- The joint charge retains the multiplicity of all incidences except for
the at most two triangles containing both hubs. -/
lemma union_price (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    (u v w : ℕ)
    (gain : u * (∑ x ∈ X, deg X r x) < v * ∑ x ∈ X, weight (deg X r x))
    (tax : ∀ i : Fin 13, v * weight i.val + w * min i.val 4 ≤ u * i.val) :
    (u + 2 * w) * (deg X r a + deg X r b) <
      v * (weight (deg X r a) + weight (deg X r b)) + w * 6 := by
  let U := fan X r a ∪ fan X r b
  have sub : U ⊆ X.powersetCard 3 := union_subset (fan_sub _ _ _) (fan_sub _ _ _)
  have cap' (x : ℝ²) : hits U x ≤ deg X r x := hits_le (a := a) (b := b) le_rfl x
  have localCost (x) (hx : x ∈ X) (xa : x ≠ a) (xb : x ≠ b) (low : deg X r x ≤ 12) :
      v * weight (deg X r x) + w * hits U x ≤ u * deg X r x := by
    have four : hits U x ≤ 4 := by
      unfold hits U
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add (two_hits gp ha hx (Ne.symm xa)) (two_hits gp hb hx (Ne.symm xb)))
    exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_left w (le_min (cap' x) four))).trans
      (tax ⟨deg X r x, by omega⟩)
  have aux := pool X _ _ ha hb ne two u v w localCost gain
  rw [count_hits sub] at aux
  have small : (fan X r a ∩ fan X r b).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (two_hits (r := r) gp ha hb ne)
    intro T ht
    obtain ⟨left,right⟩ := mem_inter.mp ht
    exact mem_filter.mpr ⟨left,(mem_filter.mp (mem_filter.mp right).1).2⟩
  have big : deg X r a + deg X r b ≤ U.card + 2 := by
    have h : U.card + (fan X r a ∩ fan X r b).card = deg X r a + deg X r b :=
      card_union_add_card_inter _ _
    omega
  have a' := Nat.mul_le_mul_left w (cap' a)
  have b' := Nat.mul_le_mul_left w (cap' b)
  have both := Nat.mul_le_mul_left w big
  rw [mul_left_comm w 3] at aux
  simp only [mul_add,add_mul,mul_assoc,mul_comm w 6,mul_comm w 2] at aux both ⊢
  omega

theorem deficit_bound (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b)
    (gain : positive X r D)
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) :
    D < 2077 := by
  by_contra! high
  have price := union_price gp ha hb ne two 4713884 23310 3232572 (scale_gain gain (by decide) (by omega)) (by decide)
  have hub (x) (hx : x ∈ X) (h : 13 ≤ deg X r x) :
      23310 * weight (deg X r x) + 9718128 ≤ 11179028 * deg X r x := by
    have up : deg X r x ≤ 36 := cap size gp hx
    have num : ∀ i : Fin 37, 13 ≤ i.val → 23310 * weight i.val + 9718128 ≤ 11179028 * i.val := by decide
    exact num ⟨deg X r x,Nat.lt_succ_of_le up⟩ h
  have := hub a ha da
  have := hub b hb db
  omega

/-- Near the upper limit both fans have the largest possible size. -/
theorem saturated (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b)
    (gain : positive X r D)
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    (high : 1992 ≤ D) : deg X r a = 36 ∧ deg X r b = 36 := by
  have price := union_price gp ha hb ne two 4692719 23310 3169077
    (scale_gain gain (by decide) (by omega)) (by decide)
  have hub (x) (hx : x ∈ X) (h : 13 ≤ deg X r x) :
      23310 * weight (deg X r x) + 4384548 ≤ 11030873 * deg X r x ∧
      (deg X r x ≠ 36 → 23310 * weight (deg X r x) + 14635705 ≤ 11030873 * deg X r x) := by
    have up : deg X r x ≤ 36 := cap size gp hx
    have num : ∀ i : Fin 37, 13 ≤ i.val →
        23310 * weight i.val + 4384548 ≤ 11030873 * i.val ∧
        (i.val ≠ 36 → 23310 * weight i.val + 14635705 ≤ 11030873 * i.val) := by decide
    exact num ⟨deg X r x,Nat.lt_succ_of_le up⟩ h
  obtain ⟨a1,a2⟩ := hub a ha da
  obtain ⟨b1,b2⟩ := hub b hb db
  omega

lemma full_fan (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) (full : deg X r a = 36) :
    hits (fan X r a) b = 2 := by
  by_contra h
  have low := two_hits (r := r) gp ha hb ne
  have total := count_hits (fan_sub X r a)
  change (fan X r a).card = 36 at full
  have point (x) (hx : x ∈ X) : hits (fan X r a) x + (if x = b then 1 else 0) ≤
      2 + (if x = a then 34 else 0) := by
    by_cases eq : x = a
    · subst x
      have ht : hits (fan X r a) a ≤ (fan X r a).card := card_filter_le _ _
      simp only [if_neg ne,if_true]
      omega
    rw [if_neg eq]
    split
    · subst x
      omega
    · have := two_hits (r := r) gp ha hx (Ne.symm eq)
      omega
  have both := sum_le_sum point
  rw [sum_add_distrib,total,sum_ite_eq',if_pos hb,sum_add_distrib,sum_const,smul_eq_mul,
    size,sum_ite_eq',if_pos ha] at both
  omega

/-- Deleting the two hubs leaves 35 sites. The two links each contribute two
incidences at every site. At most one can coincide there, and at most two
can coincide in total. -/
lemma saturation_hits (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (fa : deg X r a = 36) (fb : deg X r b = 36) :
    let L := (X.erase a).erase b
    (∀ x ∈ L, 3 ≤ deg X r x) ∧ 33 ≤ (L.filter fun x => 4 ≤ hits (fan X r a ∪ fan X r b) x).card := by
  intro L
  let U := fan X r a ∪ fan X r b
  have aux (x) (hx : x ∈ L) : 3 ≤ hits U x ∧ hits U x ≤ 4 := by
    obtain ⟨xb,xa,hx'⟩ := (show x ≠ b ∧ x ≠ a ∧ x ∈ X from by
      simpa only [L,mem_erase] using hx)
    let A := (fan X r a).filter (x ∈ ·)
    let B := (fan X r b).filter (x ∈ ·)
    have ca : A.card = 2 := full_fan size gp ha hx' xa.symm fa
    have cb : B.card = 2 := full_fan size gp hb hx' xb.symm fb
    have sub : A ∩ B ⊆ {{x,a,b}} := by
      intro T ht
      obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
      obtain ⟨ta,tx⟩ := mem_filter.mp h₁
      have ai := (mem_filter.mp (mem_filter.mp ta).1).2
      have bi := (mem_filter.mp (mem_filter.mp (mem_filter.mp h₂).1).1).2
      have inc : ({x,a,b} : Finset ℝ²) ⊆ T :=
        insert_subset tx (insert_subset ai (singleton_subset_iff.mpr bi))
      apply mem_singleton.mpr
      apply Eq.symm
      apply eq_of_subset_of_card_le inc
      rw [(mem_powersetCard.mp (fan_sub X r a ta)).2,
        card_insert_of_notMem (by simp [xa,xb]),card_pair ne]
    have overlap := card_le_card sub
    rw [card_singleton] at overlap
    have count := card_union_add_card_inter A B
    have h : hits U x = (A ∪ B).card := by unfold hits U; rw [filter_union]
    omega
  have upper (x) : hits U x ≤ deg X r x := hits_le (a := a) (b := b) le_rfl x
  refine ⟨fun x hx => (aux x hx).1.trans (upper x),?_⟩
  have n : L.card = 35 := by
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,size]
  have inter : (fan X r a ∩ fan X r b).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (two_hits (r := r) gp ha hb ne)
    intro T ht
    obtain ⟨ta,tb⟩ := mem_inter.mp ht
    exact mem_filter.mpr ⟨ta,(mem_filter.mp (mem_filter.mp tb).1).2⟩
  have big : 70 ≤ U.card := by
    have h : U.card + (fan X r a ∩ fan X r b).card = deg X r a + deg X r b :=
      card_union_add_card_inter _ _
    omega
  have total := count_hits (show U ⊆ X.powersetCard 3 from union_subset (fan_sub _ _ _) (fan_sub _ _ _))
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,hb⟩)] at total
  have point (x) (hx : x ∈ L) : hits U x ≤ 3 + if 4 ≤ hits U x then 1 else 0 := by
    have := (aux x hx).2
    split <;> omega
  have high := sum_le_sum point
  rw [sum_add_distrib,sum_const,smul_eq_mul,n,← card_filter] at high
  have := upper a
  have := upper b
  change hits U a + (hits U b + ∑ x ∈ L, hits U x) = 3 * U.card at total
  change 33 ≤ (L.filter fun x => 4 ≤ hits U x).card
  omega

lemma saturation_floor (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (fa : deg X r a = 36) (fb : deg X r b = 36) :
    let L := (X.erase a).erase b
    (∀ x ∈ L, 3 ≤ deg X r x) ∧ 33 ≤ (L.filter fun x => 4 ≤ deg X r x).card := by
  obtain ⟨low,many⟩ := saturation_hits size gp ha hb ne fa fb
  refine ⟨low,many.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨xl,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xl,h.trans (hits_le (a := a) (b := b) (r := r) le_rfl x)⟩

/-- Count the light sites attaining the cap of twelve, paying for at least
33 vertices of degree at least four and two of degree at least three. -/
lemma saturation_cost (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (fa : deg X r a = 36) (fb : deg X r b = 36)
    (gain : positive X r D) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    (u c t p : ℕ) (hu : u ≤ 4196711 + 249 * D)
    (tab : ∀ i : Fin 13, 3 ≤ i.val →
      23310 * weight i.val + c + t * (if 4 ≤ i.val then 1 else 0) ≤
        u * i.val + p * (if i.val = 12 then 1 else 0)) :
    72*u + 35*c + 33*t < 23310*33696 + p * (X.filter fun x => deg X r x = 12).card := by
  let L := (X.erase a).erase b
  obtain ⟨low,many⟩ := saturation_floor size gp ha hb ne fa fb
  change 33 ≤ (L.filter fun x => 4 ≤ deg X r x).card at many
  have point (x) (hx : x ∈ L) :
      23310 * weight (deg X r x) + c + t * (if 4 ≤ deg X r x then 1 else 0) ≤
        u * deg X r x + p * (if deg X r x = 12 then 1 else 0) := by
    obtain ⟨xb,xa,hx'⟩ := (show x ≠ b ∧ x ≠ a ∧ x ∈ X from by
      simpa only [L,mem_erase] using hx)
    have lim : deg X r x < 13 := lt_of_not_ge (fun h => (two x hx' h).elim xa xb)
    exact tab ⟨_,lim⟩ (low x hx)
  have n : L.card = 35 := by
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,size]
  have total := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,← card_filter] at total
  have cost := Nat.mul_le_mul_left t many
  have sub : L ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
  have bound := Nat.mul_le_mul_left p (card_le_card (filter_subset_filter (fun x => deg X r x = 12) sub))
  have h := (Nat.mul_le_mul_right (∑ x ∈ X, deg X r x) hu).trans_lt gain
  have splitSum (f : ℝ² → ℕ) : (∑ x ∈ X, f x) = f a + (f b + ∑ x ∈ L, f x) := by
    rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,hb⟩)]
  rw [splitSum,splitSum (fun x => weight (deg X r x)),fa,fb,
    show weight 36 = 16848 by decide,mul_add u,mul_add u,mul_comm u 36] at h
  rw [mul_comm t 33] at cost
  omega

theorem high_profile (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b)
    (gain : positive X r D) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    (high : 1992 ≤ D) :
    let N := (X.filter fun x => deg X r x = 12).card
    D ≤ 2059 ∧ 8 ≤ N ∧ (2024 ≤ D → 17 ≤ N) ∧ (2058 ≤ D → 33 ≤ N) := by
  obtain ⟨fa,fb⟩ := saturated size gp ha hb ne da db gain two high
  have step := saturation_cost size gp ha hb ne fa fb gain two
  intro N
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! huge
    have := step 4709651 10702383 2177109 0 (by omega) (by decide)
    omega
  · have := step 4692719 10651587 2338409 313688 (by omega) (by decide)
    unfold N
    omega
  · intro h
    have := step 4700687 10675491 2346377 249944 (by omega) (by decide)
    unfold N
    omega
  · intro h
    have := step 4709153 10700889 2354843 182216 (by omega) (by decide)
    unfold N
    omega

lemma within_disk (h : 0 < hits (fan X r a) b) : dist a b ≤ 2*r := by
  obtain ⟨T,hT⟩ := card_pos.mp h
  obtain ⟨hf,hb⟩ := mem_filter.mp hT
  obtain ⟨hmem,o,ho⟩ := mem_filter.mp hf
  have e := dist_triangle a o b
  rw [ho a (mem_filter.mp hmem).2,dist_comm o b,ho b hb] at e
  linarith

/-- With two different common neighbours equality in the disk bound
would force both neighbours to be the midpoint. -/
lemma strict_lens {x y : ℝ²} (xy : x ≠ y)
    (ax : dist a x ≤ 2*r) (bx : dist b x ≤ 2*r)
    (ay : dist a y ≤ 2*r) (by' : dist b y ≤ 2*r) : dist a b < 4*r := by
  by_contra! wide
  have eq (t : ℝ²) (at' : dist a t ≤ 2*r) (bt : dist b t ≤ 2*r) :
      a 0 + b 0 = 2*t 0 ∧ a 1 + b 1 = 2*t 1 := by
    have h1 := pow_le_pow_left₀ dist_nonneg at' 2
    have h2 := pow_le_pow_left₀ dist_nonneg bt 2
    have h3 := pow_le_pow_left₀ (by linarith [show 0 ≤ dist a t from dist_nonneg] : 0 ≤ 4*r) wide 2
    rw [DiskIncidences.dist_sq] at h1 h2 h3
    have z : (a 0 + b 0 - 2*t 0)^2 + (a 1 + b 1 - 2*t 1)^2 ≤ 0 := by
      linarith only [h1,h2,h3]
    constructor <;> nlinarith only [z,sq_nonneg (a 0 + b 0 - 2*t 0),sq_nonneg (a 1 + b 1 - 2*t 1)]
  obtain ⟨x0,x1⟩ := eq x ax bx
  obtain ⟨y0,y1⟩ := eq y ay by'
  exact xy (DiskIncidences.ext2 (by linarith) (by linarith))

/-- A common *path*, as opposed to just three common vertices, forces
its two end points to be symmetric about the midpoint of the hubs. -/
theorem shared_path (gp : InGeneralPosition (X : Set ℝ²))
    {x y z : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (ab : a ≠ b) (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z)
    (bx : b ≠ x) (by' : b ≠ y) (bz : b ≠ z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ayx : OnCircleOfRadius {a,y,x} r) (axz : OnCircleOfRadius {a,x,z} r)
    (byx : OnCircleOfRadius {b,y,x} r) (bxz : OnCircleOfRadius {b,x,z} r) :
    y + z = a + b := by
  obtain ⟨p,hp⟩ := ayx
  obtain ⟨q,hq⟩ := axz
  obtain ⟨u,hu⟩ := byx
  obtain ⟨v,hv⟩ := bxz
  have four (i j k l : ℝ²) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) : ({i,j,k,l} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [ij,ik,il]),card_insert_of_notMem (by simp [jk,jl]),card_pair kl]
  have pq := DiskIncidences.centres_ne gp.2 ha hy hx hz (four _ _ _ _ ay ax az xy.symm yz xz) hp hq
  have uv := DiskIncidences.centres_ne gp.2 hb hy hx hz (four _ _ _ _ by' bx bz xy.symm yz xz) hu hv
  have pu : p ≠ u := by
    refine DiskIncidences.centres_ne (r := r) gp.2 hx ha hy hb
      (four _ _ _ _ ax.symm xy bx.symm ay ab by'.symm) ?_ ?_
    · intro w hw
      apply hp
      simp only [mem_insert,mem_singleton] at hw ⊢
      tauto
    · intro w hw
      apply hu
      simp only [mem_insert,mem_singleton] at hw ⊢
      tauto
  have qv : q ≠ v := by
    refine DiskIncidences.centres_ne (r := r) gp.2 hx ha hz hb
      (four _ _ _ _ ax.symm xz bx.symm az ab bz.symm) ?_ ?_
    · intro w hw
      apply hq
      simp only [mem_insert,mem_singleton] at hw ⊢
      tauto
    · intro w hw
      apply hv
      simp only [mem_insert,mem_singleton] at hw ⊢
      tauto
  have e1 := DiskIncidences.chord_sum ax pq (hp a (by simp)) (hq a (by simp))
    (hp x (by simp)) (hq x (by simp))
  have e2 := DiskIncidences.chord_sum bx uv (hu b (by simp)) (hv b (by simp))
    (hu x (by simp)) (hv x (by simp))
  have e3 := DiskIncidences.chord_sum xy pu (hp x (by simp)) (hu x (by simp))
    (hp y (by simp)) (hu y (by simp))
  have e4 := DiskIncidences.chord_sum xz qv (hq x (by simp)) (hv x (by simp))
    (hq z (by simp)) (hv z (by simp))
  suffices x + x + (y + z) = x + x + (a + b) from add_left_cancel this
  calc
    x + x + (y + z) = (x + y) + (x + z) := by abel
    _ = (a + x) + (b + x) := by rw [e1,e2,e3,e4]; abel
    _ = x + x + (a + b) := by abel

def common (X : Finset ℝ²) (r : ℝ) (a b : ℝ²) : Finset ℝ² :=
  X.filter fun x =>
    0 < ((fan X r a).filter fun T => x ∈ T ∧ x ≠ a).card ∧
    0 < ((fan X r b).filter fun T => x ∈ T ∧ x ≠ b).card

lemma lens_distance (twelve : 12 ≤ (common X r a b).card) : dist a b < 4*r := by
  have two : 1 < (common X r a b).card := by omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp two
  have aux (u v : ℝ²) (h : 0 < ((fan X r u).filter fun T => v ∈ T ∧ v ≠ u).card) :
      dist u v ≤ 2*r := by
    obtain ⟨T,hT⟩ := card_pos.mp h
    obtain ⟨ht,hv,_⟩ := mem_filter.mp hT
    exact within_disk (X := X) (card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,hv⟩⟩)
  obtain ⟨_,ax,bx⟩ := mem_filter.mp hx
  obtain ⟨_,ay,by'⟩ := mem_filter.mp hy
  exact strict_lens xy (aux a x ax) (aux b x bx) (aux a y ay) (aux b y by')

/-- Under saturation all 35 other sites are common neighbours. -/
lemma all_shared (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (fa : deg X r a = 36) (fb : deg X r b = 36) : (common X r a b).card = 35 := by
  have aux (u v : ℝ²) (hu : u ∈ X) (hv : v ∈ X) (vu : v ≠ u) (f : deg X r u = 36) :
      0 < ((fan X r u).filter fun T => v ∈ T ∧ v ≠ u).card := by
    have pos : 0 < hits (fan X r u) v := by rw [full_fan size gp hu hv vu.symm f]; decide
    obtain ⟨T,ht⟩ := card_pos.mp pos
    obtain ⟨ht,hv'⟩ := mem_filter.mp ht
    exact card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,hv',vu⟩⟩
  have eq : common X r a b = (X.erase a).erase b := by
    ext x
    simp only [common,mem_filter,mem_erase]
    constructor
    · rintro ⟨hx,ax,bx⟩
      obtain ⟨_,h⟩ := card_pos.mp ax
      obtain ⟨_,k⟩ := card_pos.mp bx
      exact ⟨(mem_filter.mp k).2.2,(mem_filter.mp h).2.2,hx⟩
    · rintro ⟨xb,xa,hx⟩
      exact ⟨hx,aux a x ha hx xa fa,aux b x hb hx xb fb⟩
  rw [eq,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,size]

/-- A chord of T has a second completion with the same circumradius. -/
def matched (X B T : Finset ℝ²) : Prop :=
  B ⊆ T ∧ ∃ U ∈ X.powersetCard 3, B ⊆ U ∧ U ≠ T ∧
    ∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s

def closedTriangles (X : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 3).filter fun T => ∀ B ∈ T.powersetCard 2, matched X B T

def pairs (X B : Finset ℝ²) :=
  ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r))

def deficit (X : Finset ℝ²) : ℕ := ∑ B ∈ X.powersetCard 2, (34 - (pairs X B).card)

lemma count_partners (gp : InGeneralPosition (X : Set ℝ²)) (B : Finset ℝ²)
    (hB : B ∈ X.powersetCard 2) :
    (pairs X B).card ≤ ((X.powersetCard 3).filter (matched X B)).card := by
  obtain ⟨c,track,edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hB
  have decode {T U} (h : (T,U) ∈ pairs X B) :
      T ∈ X.powersetCard 3 ∧ B ⊆ T ∧ U ∈ X.powersetCard 3 ∧ B ⊆ U ∧ U ≠ T ∧
      ∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s := by
    obtain ⟨hprod,ne,eq⟩ := mem_filter.mp h
    obtain ⟨ht,hu⟩ := mem_product.mp hprod
    exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,(mem_filter.mp hu).1,(mem_filter.mp hu).2,ne,eq⟩
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨T,U⟩ h
    obtain ⟨ht,bt,hu,bu,ne,eq⟩ := decode h
    exact mem_filter.mpr ⟨ht,bt,U,hu,bu,ne,eq⟩
  · rintro ⟨T,U⟩ h ⟨T',V⟩ h' e
    change T = T' at e
    subst T'
    let F := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun R => c R = c T
    have cap' : F.card ≤ 2 := edge_fiber X B c (c T) sz (edges B sub sz _)
    have inF (W) (hw : (T,W) ∈ pairs X B) : T ∈ F ∧ W ∈ F ∧ W ≠ T := by
      obtain ⟨ht,bt,ht',bt',ne,s,hs,hs'⟩ := decode hw
      obtain ⟨tx,t3⟩ := mem_powersetCard.mp ht
      obtain ⟨wx,w3⟩ := mem_powersetCard.mp ht'
      have eq := ((track W wx w3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ht,bt⟩,rfl⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨ht',bt'⟩,eq⟩,ne⟩
    obtain ⟨ht,hu,ut⟩ := inF U h
    obtain ⟨_,hv,vt⟩ := inF V h'
    suffices U = V by rw [this]
    by_contra uv
    have inc : ({U,V,T} : Finset (Finset ℝ²)) ⊆ F :=
      insert_subset hu (insert_subset hv (singleton_subset_iff.mpr ht))
    have bound := card_le_card inc
    rw [card_insert_of_notMem (by simp [uv,ut]),card_pair vt] at bound
    omega

/-- A global consequence at *all* radii. Each triangle missing a partner
costs at least one of the 666 + D unpaired chord incidences. -/
theorem incidence_bound (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    7104 ≤ deficit X + (closedTriangles X).card ∧
    (∑ B ∈ X.powersetCard 2, ((X.powersetCard 3).filter (matched X B)).card) ≤
      15540 + (closedTriangles X).card := by
  have lower (B) (hb : B ∈ X.powersetCard 2) : 34 ≤
      (34 - (pairs X B).card) + ((X.powersetCard 3).filter (matched X B)).card := by
    have := count_partners gp B hb
    omega
  have upper (T) (ht : T ∈ X.powersetCard 3) :
      ((X.powersetCard 2).filter (fun B => matched X B T)).card ≤
        2 + (if T ∈ closedTriangles X then 1 else 0) := by
    obtain ⟨_,sz⟩ := mem_powersetCard.mp ht
    let M := (X.powersetCard 2).filter (fun B => matched X B T)
    have inc : M ⊆ T.powersetCard 2 := by
      intro B hb
      obtain ⟨bx,bt⟩ := mem_filter.mp hb
      exact mem_powersetCard.mpr ⟨bt.1,(mem_powersetCard.mp bx).2⟩
    have three : (T.powersetCard 2).card = 3 := by rw [card_powersetCard,sz]; decide
    change M.card ≤ _
    split
    · exact (card_le_card inc).trans three.le
    · rename_i no
      by_contra! big
      have eq := eq_of_subset_of_card_le inc (by omega)
      apply no
      refine mem_filter.mpr ⟨ht,fun B hb => ?_⟩
      have hmem : B ∈ M := eq.symm ▸ hb
      exact (mem_filter.mp hmem).2
  have lo := sum_le_sum lower
  have hi := sum_le_sum upper
  rw [sum_const,smul_eq_mul,card_powersetCard,size,sum_add_distrib] at lo
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_powersetCard,size,← card_filter] at hi
  have eq : ((X.powersetCard 3).filter (· ∈ closedTriangles X)) = closedTriangles X := by
    ext T
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [eq] at hi
  rw [show Nat.choose 37 2 = 666 by decide] at lo
  rw [show Nat.choose 37 3 = 7770 by decide] at hi
  rw [← exchange (X.powersetCard 2) (X.powersetCard 3) (matched X)] at hi
  unfold deficit
  omega

/-- Ordered pairs of distinct triangles sharing the chord and radius
such that *both* triangles have partners along all three sides. -/
def closedPairs (X B : Finset ℝ²) :=
  (pairs X B).filter fun p => p.1 ∈ closedTriangles X ∧ p.2 ∈ closedTriangles X

lemma closed_pair_bound (gp : InGeneralPosition (X : Set ℝ²))
    (B : Finset ℝ²) (hb : B ∈ X.powersetCard 2) :
    2 * ((closedTriangles X).filter (B ⊆ ·)).card ≤
      ((X.powersetCard 3).filter (matched X B)).card + (closedPairs X B).card := by
  let P := pairs X B
  let A := P.filter fun p => p.1 ∈ closedTriangles X
  let E := P.filter fun p => p.2 ∈ closedTriangles X
  let C := (closedTriangles X).filter (B ⊆ ·)
  have both : C ⊆ A.image Prod.fst ∩ E.image Prod.snd := by
    intro T h
    obtain ⟨hc,bt⟩ := mem_filter.mp h
    obtain ⟨ht,all⟩ := mem_filter.mp hc
    obtain ⟨_,U,hu,bu,ne,s,ts,us⟩ := all B (mem_powersetCard.mpr ⟨bt,(mem_powersetCard.mp hb).2⟩)
    have tu : (T,U) ∈ P := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨ht,bt⟩,mem_filter.mpr ⟨hu,bu⟩⟩,ne,s,ts,us⟩
    have ut : (U,T) ∈ P := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hu,bu⟩,mem_filter.mpr ⟨ht,bt⟩⟩,ne.symm,s,us,ts⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(T,U),mem_filter.mpr ⟨tu,hc⟩,rfl⟩,
      mem_image.mpr ⟨(U,T),mem_filter.mpr ⟨ut,hc⟩,rfl⟩⟩
  have ca : C.card ≤ A.card :=
    (card_le_card (both.trans inter_subset_left)).trans card_image_le
  have ce : C.card ≤ E.card :=
    (card_le_card (both.trans inter_subset_right)).trans card_image_le
  have united : A ∪ E ⊆ P := union_subset (filter_subset _ _) (filter_subset _ _)
  have inside : A ∩ E = closedPairs X B := by
    ext t
    simp only [A,E,P,closedPairs,mem_inter,mem_filter]
    tauto
  have upper := (card_le_card united).trans (count_partners gp B hb)
  have sum := card_union_add_card_inter A E
  rw [inside] at sum
  change 2 * C.card ≤ _
  omega

/-- Two possibly different chords. The latter supports at least eight
distinct radii for which both completions have all three partners. -/
def RichChords (X : Finset ℝ²) : Prop :=
  (∃ B ∈ X.powersetCard 2, 23 ≤ ((closedTriangles X).filter (B ⊆ ·)).card) ∧
  (∃ B ∈ X.powersetCard 2, 15 ≤ (closedPairs X B).card)

theorem rich_chords (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (many : 5028 ≤ (closedTriangles X).card) : RichChords X := by
  have total : (∑ B ∈ X.powersetCard 2, ((closedTriangles X).filter (B ⊆ ·)).card) =
      3 * (closedTriangles X).card := by
    rw [exchange (X.powersetCard 2) (closedTriangles X) (fun B T => B ⊆ T)]
    have each (T) (ht : T ∈ closedTriangles X) :
        ((X.powersetCard 2).filter (· ⊆ T)).card = 3 := by
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
      rw [restrict_below X T sub,card_powersetCard,sz]
      decide
    rw [sum_congr rfl each,sum_const,smul_eq_mul,mul_comm]
  have n : (X.powersetCard 2).card = 666 := by rw [card_powersetCard,size]; decide
  constructor
  · by_contra! few
    have small := sum_le_sum fun B hb => Nat.le_of_lt_succ (few B hb)
    rw [total,sum_const,smul_eq_mul,n] at small
    omega
  · by_contra! few
    have small := sum_le_sum fun B hb => Nat.le_of_lt_succ (few B hb)
    rw [sum_const,smul_eq_mul,n] at small
    have both := sum_le_sum (closed_pair_bound gp)
    rw [← mul_sum,total,sum_add_distrib] at both
    have upper := (incidence_bound size gp).2
    omega

/-- A finite form of Turán's bound. Count the diagonal as a conflict. -/
lemma sparse_selection {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (S : Finset α)
    (refl : ∀ x ∈ S, R x x) (k : ℕ)
    (few : k * (∑ x ∈ S, (S.filter (R x)).card) < S.card ^ 2) :
    ∃ W ⊆ S, W.card = k+1 ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ R x y := by
  classical
  induction k generalizing S with
  | zero =>
    have pos : 0 < S.card := Nat.pos_of_ne_zero fun e => by rw [e] at few; simp at few
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
  | succ k ih =>
    have pos : 0 < S.card := Nat.pos_of_ne_zero fun e => by rw [e] at few; simp at few
    obtain ⟨x,hx,least⟩ := exists_min_image S (fun x => (S.filter (R x)).card) (card_pos.mp pos)
    let N := S.filter (R x)
    let T := S \ N
    have ns : N ⊆ S := filter_subset _ _
    have ts : T ⊆ S := sdiff_subset
    have parts : T.card + N.card = S.card := by
      unfold T
      rw [card_sdiff_of_subset ns,Nat.sub_add_cancel (card_le_card ns)]
    have low : N.card ^ 2 ≤ ∑ z ∈ N, (S.filter (R z)).card := by
      simpa only [sum_const,smul_eq_mul,sq] using
        (sum_le_sum (s := N) fun z hz => show N.card ≤ (S.filter (R z)).card from least z (ns hz))
    have smaller : (∑ z ∈ T, (T.filter (R z)).card) + N.card ^ 2 ≤
        ∑ z ∈ S, (S.filter (R z)).card := by
      rw [← sum_sdiff ns (f := fun z => (S.filter (R z)).card)]
      exact Nat.add_le_add (sum_le_sum fun z _ => card_le_card (filter_subset_filter _ ts)) low
    have ok : k * (∑ z ∈ T, (T.filter (R z)).card) < T.card ^ 2 := by
      by_contra! bad
      rw [← parts] at few
      have aux := (Nat.mul_le_mul_left (k+1) smaller).trans_lt few
      have hsq : 2 * T.card * (k*N.card) ≤ T.card^2 + (k*N.card)^2 :=
        two_mul_le_add_sq _ _
      have kpos : 0 < k := by
        by_contra! zero
        have h : k = 0 := by omega
        subst k
        simp at bad
        rw [bad] at aux
        simp at aux
      nlinarith only [Nat.mul_lt_mul_of_pos_left aux kpos,Nat.mul_le_mul_left (k+1) bad,hsq]
    obtain ⟨W,wt,wc,wi⟩ := ih T (fun z hz => refl z (ts hz)) ok
    have sep (z) (hz : z ∈ W) : ¬ R x z :=
      fun h => (mem_sdiff.mp (wt hz)).2 (mem_filter.mpr ⟨ts (wt hz),h⟩)
    have out : x ∉ W := fun h => sep x h (refl x hx)
    refine ⟨insert x W,insert_subset hx (wt.trans ts),by rw [card_insert_of_notMem out,wc],?_⟩
    intro i hi j hj ij
    rcases mem_insert.mp hi with ei|iw <;> rcases mem_insert.mp hj with ej|jw
    · exact (ij (ei.trans ej.symm)).elim
    · subst i; exact sep _ jw
    · subst j; exact fun h => sep _ iw (sym _ _ h)
    · exact wi _ iw _ jw ij

/-- Sites completing a fixed chord to a fully matched triangle. -/
def tips (X B : Finset ℝ²) : Finset ℝ² :=
  (X \ B).filter fun x => insert x B ∈ closedTriangles X

lemma tips_size (B : Finset ℝ²) (hb : B ∈ X.powersetCard 2) :
    (tips X B).card = ((closedTriangles X).filter (B ⊆ ·)).card := by
  obtain ⟨_,bs⟩ := mem_powersetCard.mp hb
  refine card_bij (fun x _ => insert x B) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,subset_insert _ _⟩
  · intro x hx y _ eq
    have h : x ∈ insert y B := eq ▸ mem_insert_self x B
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp (mem_filter.mp hx).1).2
  · intro T ht
    obtain ⟨tc,bt⟩ := mem_filter.mp ht
    obtain ⟨tx,sz⟩ := mem_powersetCard.mp (mem_filter.mp tc).1
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ B).card = 1 by rw [card_sdiff_of_subset bt,sz,bs])
    have inT : x ∈ T \ B := by rw [hx]; simp
    have e : insert x B = T := by rw [← singleton_union,← hx,sdiff_union_of_subset bt]
    refine ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨tx (mem_sdiff.mp inT).1,(mem_sdiff.mp inT).2⟩,?_⟩,e⟩
    rwa [e]

/-- A is an opposite chord for B if the two completions of A are
the two endpoints of B and yield equal circumradii. -/
def opp (X B : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 2).filter fun A => ∃ p ∈ pairs X A, (p.1 \ A) ∪ (p.2 \ A) = B

lemma opp_budget (gp : InGeneralPosition (X : Set ℝ²)) (size : X.card = 37) :
    2 * (∑ B ∈ X.powersetCard 2, (opp X B).card) ≤ 23310 := by
  let f := fun A (p : Finset ℝ² × Finset ℝ²) => (p.1 \ A) ∪ (p.2 \ A)
  let R := fun B A => ∃ p ∈ pairs X A, f A p = B
  have row (A) (ha : A ∈ X.powersetCard 2) :
      2 * ((X.powersetCard 2).filter fun B => R B A).card ≤
        ((X.powersetCard 3).filter (matched X A)).card := by
    let Q := (X.powersetCard 2).filter fun B => R B A
    have two (B) (hb : B ∈ Q) : 2 ≤ ((pairs X A).filter fun p => f A p = B).card := by
      obtain ⟨⟨T,U⟩,h,e⟩ := (mem_filter.mp hb).2
      obtain ⟨prod,ne,s,hs,hu⟩ := mem_filter.mp h
      obtain ⟨t,u⟩ := mem_product.mp prod
      have h' : (U,T) ∈ pairs X A := mem_filter.mpr ⟨mem_product.mpr ⟨u,t⟩,Ne.symm ne,s,hu,hs⟩
      have e' : f A (U,T) = B := (union_comm _ _).trans e
      exact one_lt_card.mpr ⟨(T,U),mem_filter.mpr ⟨h,e⟩,(U,T),mem_filter.mpr ⟨h',e'⟩,
        fun htu => ne (congrArg Prod.snd htu)⟩
    have total := sum_le_sum two
    rw [sum_const,smul_eq_mul,mul_comm,exchange Q (pairs X A) (fun B p => f A p = B)] at total
    have up (p) (_ : p ∈ pairs X A) : (Q.filter fun B => f A p = B).card ≤ 1 :=
      card_le_one.mpr fun _ h _ h' => (mem_filter.mp h).2.symm.trans (mem_filter.mp h').2
    have cost := sum_le_sum up
    rw [sum_const,smul_eq_mul,mul_one] at cost
    exact (total.trans cost).trans (count_partners gp A ha)
  have bound := (incidence_bound size gp).2
  have cap' : (closedTriangles X).card ≤ 7770 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard,size]
    decide
  change 2 * (∑ B ∈ X.powersetCard 2, ((X.powersetCard 2).filter (R B)).card) ≤ _
  rw [exchange _ _ R,mul_sum]
  exact (sum_le_sum row).trans (by omega)

lemma tip_sum (X : Finset ℝ²) : (∑ B ∈ X.powersetCard 2, (tips X B).card) = 3 * (closedTriangles X).card := by
  rw [sum_congr rfl (fun B hb => tips_size B hb)]
  rw [exchange (X.powersetCard 2) (closedTriangles X) (fun B T => B ⊆ T)]
  have each (T) (ht : T ∈ closedTriangles X) :
      ((X.powersetCard 2).filter (· ⊆ T)).card = 3 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    rw [restrict_below X T sub,card_powersetCard,sz]
    decide
  rw [sum_congr rfl each,sum_const,smul_eq_mul,mul_comm]

lemma favorable_chord (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (many : 5028 ≤ (closedTriangles X).card) :
    ∃ B ∈ X.powersetCard 2, 128 + 4 * (opp X B).card < 9 * (tips X B).card := by
  have total := tip_sum X
  by_contra! few
  have h := sum_le_sum few
  rw [← mul_sum,total,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,card_powersetCard,size,
    show Nat.choose 37 2 = 666 by decide] at h
  have := opp_budget gp size
  omega

lemma opp_count (B : Finset ℝ²) (S : Finset ℝ²) :
    (∑ x ∈ S, (S.filter fun y => {x,y} ∈ opp X B).card) ≤ 2 * (opp X B).card := by
  have row (x : ℝ²) (_ : x ∈ S) : (S.filter fun y => {x,y} ∈ opp X B).card ≤
      ((opp X B).filter (x ∈ ·)).card := by
    refine card_le_card_of_injOn (fun y => ({x,y} : Finset ℝ²)) ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,by simp⟩
    · intro y _ z _ eq
      change ({x,y} : Finset ℝ²) = {x,z} at eq
      have yy : y ∈ ({x,z} : Finset ℝ²) := eq ▸ (by simp : y ∈ ({x,y} : Finset ℝ²))
      have zz : z ∈ ({x,y} : Finset ℝ²) := eq.symm ▸ (by simp : z ∈ ({x,z} : Finset ℝ²))
      simp only [mem_insert,mem_singleton] at yy zz
      grind
  have col (A) (ha : A ∈ opp X B) : (S.filter (· ∈ A)).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (mem_powersetCard.mp (mem_filter.mp ha).1).2.le
    exact fun _ h => (mem_filter.mp h).2
  have h := sum_le_sum row
  rw [exchange S (opp X B) (fun x A => x ∈ A)] at h
  exact h.trans (by simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum col)

/-- For a given chord, choose a transversal of seven different radii
that also avoids all opposite-chord equalities. -/
def SevenTips (X B : Finset ℝ²) : Prop :=
  ∃ W ⊆ tips X B, W.card = 7 ∧
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (¬ ∃ s, OnCircleOfRadius (insert x B) s ∧ OnCircleOfRadius (insert y B) s) ∧
      {x,y} ∉ opp X B

lemma first_selection (gp : InGeneralPosition (X : Set ℝ²))
    {B : Finset ℝ²} (hb : B ∈ X.powersetCard 2)
    (h : 128 + 4 * (opp X B).card < 9 * (tips X B).card) : SevenTips X B := by
  obtain ⟨bx,b2⟩ := mem_powersetCard.mp hb
  obtain ⟨c,track,edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
  let S := tips X B
  let R := fun x y => c (insert x B) = c (insert y B) ∨ ({x,y} : Finset ℝ²) ∈ opp X B
  have sym (x y) (e : R x y) : R y x := by
    unfold R
    rw [pair_comm]
    exact e.imp Eq.symm id
  have row (x) (_ : x ∈ S) :
      (S.filter (R x)).card ≤ 2 + (S.filter fun y => {x,y} ∈ opp X B).card := by
    let A := (X \ B).filter fun y => c (insert y B) = c (insert x B)
    let C := S.filter fun y => {x,y} ∈ opp X B
    have sub : S.filter (R x) ⊆ A ∪ C := by
      intro y hy
      obtain ⟨ys,eq|opp'⟩ := mem_filter.mp hy
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_filter.mp ys).1,eq.symm⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ys,opp'⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (edges B bx b2 _) le_rfl))
  have bound := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul] at bound
  have cost := opp_count (X := X) B S
  change 128 + 4 * (opp X B).card < 9 * S.card at h
  have few : 6 * (∑ x ∈ S, (S.filter (R x)).card) < S.card ^ 2 := by
    have quad : 39 * S.card ≤ S.card ^ 2 + 381 := by
      have z := two_mul_le_add_sq (2*S.card) 39
      nlinarith only [z]
    omega
  obtain ⟨W,ws,wc,wi⟩ := sparse_selection R sym S (fun _ _ => Or.inl rfl) 6 few
  refine ⟨W,ws,wc,?_⟩
  intro x hx y hy ne
  have real (z) (hz : z ∈ W) (s) (on : OnCircleOfRadius (insert z B) s) : c (insert z B) = s := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (ws hz)).2).1
    exact (track _ sub sz s).mpr on
  exact ⟨fun ⟨s,hs,hs'⟩ => wi x hx y hy ne
    (Or.inl ((real x hx s hs).trans (real y hy s hs').symm)),fun e => wi x hx y hy ne (Or.inr e)⟩

/-- Through a fixed edge of a base triangle there is at most one other
completion. Here the omitted third vertex is v. -/
lemma cross_one {S : Finset ℝ²} {u v x : ℝ²}
    (c : Finset ℝ² → ℝ)
    (edges : ∀ A ⊆ X, A.card = 2 → ∀ s, ((X \ A).filter fun z => c (insert z A) = s).card ≤ 2)
    (hu : u ∈ X) (hv : v ∈ X) (uv : u ≠ v) (hx : x ∈ X) (xu : x ≠ u) (xv : x ≠ v)
    (sub : ∀ y ∈ S, y ∈ X ∧ y ≠ u ∧ y ≠ v) :
    (S.filter fun y => x ≠ y ∧ c {x,u,v} = c {u,x,y}).card ≤ 1 := by
  let A : Finset ℝ² := {u,x}
  let T := S.filter fun y => x ≠ y ∧ c {x,u,v} = c {u,x,y}
  have inc : insert v T ⊆ (X \ A).filter fun z => c (insert z A) = c {x,u,v} := by
    intro y hy
    rcases mem_insert.mp hy with e|h
    · subst y
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,by simp [A,uv.symm,xv.symm]⟩,?_⟩
      congr 1
      ext t
      simp only [A,mem_insert,mem_singleton]
      tauto
    · obtain ⟨ys,xy,col⟩ := mem_filter.mp h
      obtain ⟨yx,yu,_⟩ := sub y ys
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨yx,by simp [A,yu,xy.symm]⟩,?_⟩
      rw [col]
      congr 1
      ext t
      simp only [A,mem_insert,mem_singleton]
      tauto
  have out : v ∉ T := fun h => (sub v (mem_filter.mp h).1).2.2 rfl
  have cap' := (card_le_card inc).trans (edges A (insert_subset hu (singleton_subset_iff.mpr hx))
    (card_pair xu.symm) _)
  rw [card_insert_of_notMem out] at cap'
  change T.card ≤ 1
  omega

lemma merge_cost {α : Type*} (S : Finset α) (R T : α → α → Prop)
    [DecidableRel R] [DecidableRel T] :
    (∑ x ∈ S, (S.filter fun y => R x y ∨ T x y).card) ≤
      (∑ x ∈ S, (S.filter (R x)).card) + ∑ x ∈ S, (S.filter (T x)).card := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [filter_or]
  exact card_union_le _ _

/-- Every four-set consisting of the two chord endpoints and two selected
tips has four different radii. This only compares faces of each four-set. -/
def CleanBase (B S : Finset ℝ²) (n : ℕ) : Prop :=
  ∃ W ⊆ S, W.card = n ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
    HasDistinctCircumradii (insert x (insert y B))

lemma four_faces {u v x y : ℝ²} (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ s, c T = s ↔ OnCircleOfRadius T s)
    (hu : u ∈ X) (hv : v ∈ X) (uv : u ≠ v)
    (hx : x ∈ X) (xu : x ≠ u) (xv : x ≠ v)
    (hy : y ∈ X) (yu : y ≠ u) (yv : y ≠ v) (xy : x ≠ y)
    (d : c {x,u,v} ≠ c {y,u,v}) (op : ({x,y} : Finset ℝ²) ∉ opp X {u,v})
    (d1 : c {x,u,v} ≠ c {u,x,y}) (d2 : c {x,u,v} ≠ c {v,x,y})
    (d3 : c {y,u,v} ≠ c {u,y,x}) (d4 : c {y,u,v} ≠ c {v,y,x}) :
    HasDistinctCircumradii {x,y,u,v} := by
  have ad : ({x,y} : Finset ℝ²) ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
  have su : ({u,x,y} : Finset ℝ²) ⊆ X := insert_subset hu ad
  have sv : ({v,x,y} : Finset ℝ²) ⊆ X := insert_subset hv ad
  have cu : ({u,x,y} : Finset ℝ²).card = 3 := by simp [xu.symm,yu.symm,xy]
  have cv : ({v,x,y} : Finset ℝ²).card = 3 := by simp [xv.symm,yv.symm,xy]
  have last : c {u,x,y} ≠ c {v,x,y} := by
    intro eq
    apply op
    have ne : ({v,x,y} : Finset ℝ²) ≠ {u,x,y} := fun h => by
      have h' : v ∈ ({u,x,y} : Finset ℝ²) := h ▸ mem_insert_self _ _
      simp [uv.symm,xv.symm,yv.symm] at h'
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ad,card_pair xy⟩,({u,x,y},{v,x,y}),?_,?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨su,cu⟩,subset_insert _ _⟩,
         mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sv,cv⟩,subset_insert _ _⟩⟩,ne,
        c {v,x,y},(track _ su cu _).mp eq,(track _ sv cv _).mp rfl⟩
    · change (({u,x,y} : Finset ℝ²) \ {x,y}) ∪ ({v,x,y} \ {x,y}) = {u,v}
      rw [show ({u,x,y} : Finset ℝ²) \ {x,y} = {u} by
        ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind,
        show ({v,x,y} : Finset ℝ²) \ {x,y} = {v} by
        ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind,singleton_union]
  rw [pair_comm y x] at d3 d4
  let Q : Finset ℝ² := {x,y,u,v}
  have sub : Q ⊆ X := insert_subset hx (insert_subset hy (insert_subset hu (singleton_subset_iff.mpr hv)))
  have cq : Q.card = 4 := by simp [Q,xy,xu,xv,yu,yv,uv]
  have inc : ({c {x,u,v},c {y,u,v},c {u,x,y},c {v,x,y}} : Finset ℝ) ⊆
      (Q.powersetCard 3).image c := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨{x,u,v},mem_powersetCard.mpr ⟨by simp [Q],by simp [xu,xv,uv]⟩,rfl⟩
    · exact mem_image.mpr ⟨{y,u,v},mem_powersetCard.mpr ⟨by simp [Q],by simp [yu,yv,uv]⟩,rfl⟩
    · exact mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨by intro z hz; simp only [Q,mem_insert,mem_singleton] at hz ⊢; tauto,cu⟩,rfl⟩
    · exact mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨by intro z hz; simp only [Q,mem_insert,mem_singleton] at hz ⊢; tauto,cv⟩,rfl⟩
  have four := card_le_card inc
  rw [card_insert_of_notMem (by simp [d,d1,d2]),card_insert_of_notMem (by simp [d3,d4]),
    card_pair last] at four
  have inj : Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²)) := by
    apply card_image_iff.mp
    refine le_antisymm card_image_le ?_
    rw [card_powersetCard,cq]
    exact four
  intro T tq U uq t3 u3 ne s ht hs
  exact ne (inj (mem_powersetCard.mpr ⟨tq,t3⟩) (mem_powersetCard.mpr ⟨uq,u3⟩)
    (((track _ (tq.trans sub) t3 s).mpr ht).trans ((track _ (uq.trans sub) u3 s).mpr hs).symm))

theorem clean_selection (gp : InGeneralPosition (X : Set ℝ²))
    {B S : Finset ℝ²} (hb : B ∈ X.powersetCard 2) (sub : S ⊆ X \ B)
    (k : ℕ) (few : k * (6 * S.card + 2 * (opp X B).card) < S.card ^ 2) :
    CleanBase B S (k+1) := by
  obtain ⟨bx,b2⟩ := mem_powersetCard.mp hb
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp b2
  obtain ⟨c,track,edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have hu : u ∈ X := bx (by simp)
  have hv : v ∈ X := bx (by simp)
  have cond (x) (hx : x ∈ S) : x ∈ X ∧ x ≠ u ∧ x ≠ v := by
    simpa only [mem_sdiff,mem_insert,mem_singleton,not_or] using sub hx
  let E := fun x y => c {x,u,v} = c {y,u,v}
  let O := fun x y => ({x,y} : Finset ℝ²) ∈ opp X {u,v}
  let M := fun x y => x ≠ y ∧ c {x,u,v} = c {u,x,y}
  let N := fun x y => x ≠ y ∧ c {x,u,v} = c {v,x,y}
  let C := fun x y => M x y ∨ N x y
  let R := fun x y => (E x y ∨ O x y) ∨ C x y ∨ C y x
  have eRow (x) (_ : x ∈ S) : (S.filter (E x)).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (edges {u,v} bx (card_pair uv) (c {x,u,v}))
    intro y hy
    obtain ⟨ys,col⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨sub ys,Eq.symm col⟩
  have cRow (x) (hx : x ∈ S) : (S.filter (C x)).card ≤ 2 := by
    obtain ⟨xx,xu,xv⟩ := cond x hx
    have one : (S.filter (M x)).card ≤ 1 := cross_one c edges hu hv uv xx xu xv cond
    have two : (S.filter (N x)).card ≤ 1 := by
      have h := cross_one (S := S) c edges hv hu uv.symm xx xv xu
        (fun z hz => ⟨(cond z hz).1,(cond z hz).2.2,(cond z hz).2.1⟩)
      rw [pair_comm v u] at h
      exact h
    unfold C
    rw [filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add one two)
  have sym (x y) (e : R x y) : R y x := by
    unfold R E O at e ⊢
    rw [pair_comm y x]
    exact e.imp (fun h => h.imp Eq.symm id) Or.symm
  have small : k * (∑ x ∈ S, (S.filter (R x)).card) < S.card ^ 2 := by
    have e := sum_le_sum eRow
    have m := sum_le_sum cRow
    rw [sum_const,smul_eq_mul] at e m
    have f := opp_count (X := X) {u,v} S
    have one := merge_cost S E O
    have two := merge_cost S C (fun x y => C y x)
    rw [← exchange S S C] at two
    have h := merge_cost S (fun x y => E x y ∨ O x y) (fun x y => C x y ∨ C y x)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left k ?_) few
    unfold R
    apply h.trans
    change (∑ x ∈ S, (S.filter (O x)).card) ≤ _ at f
    omega
  obtain ⟨W,ws,wc,good⟩ := sparse_selection R sym S (fun _ _ => Or.inl (Or.inl rfl)) k small
  refine ⟨W,ws,wc,?_⟩
  intro x hx y hy xy
  obtain ⟨xx,xu,xv⟩ := cond x (ws hx)
  obtain ⟨yx,yu,yv⟩ := cond y (ws hy)
  have avoid := good x hx y hy xy
  exact four_faces c track hu hv uv xx xu xv yx yu yv xy
    (fun h => avoid (.inl (.inl h))) (fun h => avoid (.inl (.inr h)))
    (fun h => avoid (.inr (.inl (.inl ⟨xy,h⟩)))) (fun h => avoid (.inr (.inl (.inr ⟨xy,h⟩))))
    (fun h => avoid (.inr (.inr (.inl ⟨xy.symm,h⟩)))) (fun h => avoid (.inr (.inr (.inr ⟨xy.symm,h⟩))))

/-- Three selections sharing one chord, and a six-tip selection on a possibly
other chord. No nesting between the tip sets is assumed. -/
theorem three_and_six (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (many : 5028 ≤ (closedTriangles X).card) :
    (∃ B ∈ X.powersetCard 2, 15 ≤ (tips X B).card ∧ SevenTips X B ∧
      CleanBase B (tips X B) 3 ∧ CleanBase B (X \ B) 5) ∧
    (∃ B ∈ X.powersetCard 2, CleanBase B (X \ B) 6) := by
  constructor
  · obtain ⟨B,hb,h⟩ := favorable_chord size gp many
    refine ⟨B,hb,by omega,first_selection gp hb h,clean_selection gp hb (filter_subset _ _) 2 ?_,
      clean_selection gp hb le_rfl 4 ?_⟩
    · change 2 * (6 * (tips X B).card + 2 * (opp X B).card) < (tips X B).card ^ 2
      have quad : 22 * (tips X B).card ≤ (tips X B).card ^ 2 + 121 := by
        nlinarith [two_mul_le_add_sq (tips X B).card 11]
      omega
    · obtain ⟨sub,bs⟩ := mem_powersetCard.mp hb
      have little : (tips X B).card ≤ (X \ B).card := card_filter_le _ _
      rw [card_sdiff_of_subset sub,size,bs] at little ⊢
      omega
  · have choice : ∃ B ∈ X.powersetCard 2, (opp X B).card ≤ 17 := by
      by_contra! h
      have bound := sum_le_sum fun B hb => (show 18 ≤ (opp X B).card from h B hb)
      rw [sum_const,smul_eq_mul,card_powersetCard,size,show Nat.choose 37 2 = 666 by decide] at bound
      have := opp_budget gp size
      omega
    obtain ⟨B,hb,h⟩ := choice
    refine ⟨B,hb,clean_selection gp hb le_rfl 5 ?_⟩
    obtain ⟨sub,bs⟩ := mem_powersetCard.mp hb
    rw [card_sdiff_of_subset sub,size,bs]
    omega

/-- The two orientations of an ordered pair are distinct. -/
lemma swap_even {α : Type*} [DecidableEq α] (P : Finset (α × α))
    (sym : ∀ p ∈ P, p.swap ∈ P) (free : ∀ p ∈ P, p.swap ≠ p) :
    Even P.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with e|⟨p,hp⟩
    · simp [e]
    have hs := sym p hp
    have ne := free p hp
    let A := (P.erase p).erase p.swap
    have small : A ⊂ P :=
      ⟨(erase_subset _ _).trans (erase_subset _ _),fun h => notMem_erase _ _ (h hs)⟩
    have sy (q) (h : q ∈ A) : q.swap ∈ A := by
      obtain ⟨e1,hq⟩ := mem_erase.mp h
      obtain ⟨e2,hq⟩ := mem_erase.mp hq
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,sym q hq⟩⟩
      · exact fun e => e2 (by simpa using congrArg Prod.swap e)
      · exact fun e => e1 (by simpa using congrArg Prod.swap e)
    have h := ih A small sy (fun q hq => free q (small.1 hq))
    have count : A.card + 2 = P.card := by
      unfold A
      have pos : 0 < (P.erase p).card := card_pos.mpr ⟨p.swap,mem_erase.mpr ⟨ne,hs⟩⟩
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hs⟩),card_erase_of_mem hp]
      rw [card_erase_of_mem hp] at pos
      omega
    rw [← count]
    exact h.add (by decide)

lemma even_deficit (X : Finset ℝ²) : Even (deficit X) := by
  have each (B : Finset ℝ²) : Even (34 - (pairs X B).card) := by
    have even : Even (pairs X B).card := by
      apply swap_even
      · rintro ⟨T,U⟩ h
        obtain ⟨prod,ne,s,t,u⟩ := mem_filter.mp h
        obtain ⟨ht,hu⟩ := mem_product.mp prod
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,ht⟩,Ne.symm ne,s,u,t⟩
      · rintro ⟨T,U⟩ h e
        exact (mem_filter.mp h).2.1 (congrArg Prod.fst e)
    rw [Nat.even_iff] at even ⊢
    omega
  unfold deficit
  generalize X.powersetCard 2 = L
  induction L using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [sum_insert hb]
    exact (each b).add ih

/-- Bounds for the actual deficit, counting both orientations. -/
theorem sharp_profile (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b)
    (gain : positive X r (deficit X)) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) :
    deficit X ≤ 2058 ∧ 5046 ≤ (closedTriangles X).card ∧
      (deficit X = 2058 → 33 ≤ (X.filter fun x => deg X r x = 12).card) := by
  have e := even_deficit X
  rw [Nat.even_iff] at e
  have high := high_profile size gp ha hb ne da db gain two
  have lim : deficit X ≤ 2058 := by
    by_cases h : 1992 ≤ deficit X
    · have := (high h).1
      omega
    · omega
  have many := (incidence_bound size gp).1
  exact ⟨lim,by omega,fun h => (high (by omega)).2.2.2 (by omega)⟩

/-- The low-deficit case gives a further completion on one chord. -/
theorem low_chord (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (low : deficit X ≤ 1991) :
    5113 ≤ (closedTriangles X).card ∧ ∃ B ∈ X.powersetCard 2, 24 ≤ (tips X B).card := by
  have h := (incidence_bound size gp).1
  refine ⟨by omega,?_⟩
  have total := tip_sum X
  by_contra! few
  have small := sum_le_sum fun B hb => Nat.le_of_lt_succ (few B hb)
  rw [total,sum_const,smul_eq_mul,card_powersetCard,size,show Nat.choose 37 2 = 666 by decide] at small
  omega


/- Five-sets with prescribed collision-free vertices

Count a five-set once at *each* vertex at which it has a collision,
including all possible common vertices. We use the
per-vertex bound from DiskIncidences and the double count of adjacent
pairs from radius_energy in the imported reduction (@thehalvo and
@bnb9001). The transfer to actual circumradii follows shared_lens.
-/

open DiskIncidences

/-- All four-point subsets pass the test. -/
def facesOK (X : Finset ℝ²) : Finset (Finset ℝ²) :=
  (X.powersetCard 5).filter fun Y =>
    ∀ Q ⊆ Y, Q.card = 4 → HasDistinctCircumradii Q

/-- A collision with a single common vertex, covering the entire five-set. -/
def atApex (X Y : Finset ℝ²) (a : ℝ²) : Prop :=
  ∃ p ∈ X.powersetCard 3, ∃ q ∈ X.powersetCard 3,
    (∃ s, OnCircleOfRadius p s ∧ OnCircleOfRadius q s) ∧
    p ∩ q = {a} ∧ p ∪ q = Y

def freeSites (X Y : Finset ℝ²) : Finset ℝ² :=
  Y.filter fun a => ¬ atApex X Y a

lemma apex_mem {Y : Finset ℝ²} (h : atApex X Y a) : a ∈ Y := by
  obtain ⟨p,_,q,_,_,inter,un⟩ := h
  have ai : a ∈ p ∩ q := by rw [inter]; simp
  rw [← un]
  exact mem_union.mpr (Or.inl (mem_inter.mp ai).1)

/-- Fixing the apex leaves 36 adjacent chords. Each has 35 possible
third vertices, so the number participating in pairs is at most 34. -/
lemma site_adjacency (size : X.card = 37) (ha : a ∈ X) (c : Finset ℝ² → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let G := (X.powersetCard 3).filter (a ∈ ·)
    (∑ p ∈ G, (G.filter (fun q => a ∈ p ∧ a ∈ q ∧ p ≠ q ∧ c p = c q ∧
      (p ∩ q).card = 2)).card) ≤ 1224 := by
  intro G
  let L := (X.powersetCard 2).filter ({a} ⊆ ·)
  have n : L.card = 36 := by
    unfold L
    rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),size,card_singleton]
    decide
  let P := fun B : Finset ℝ² => ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)
  have cost (B) (hb : B ∈ L) : (P B).card ≤ 34 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hb).1
    exact pair_ordered_le X B c size sub sz (edges B sub sz)
  rw [← card_filter_prod G G (fun p q => a ∈ p ∧ a ∈ q ∧ p ≠ q ∧ c p = c q ∧ (p ∩ q).card = 2)]
  have total := card_biUnion_le.trans (sum_le_sum cost)
  rw [sum_const,smul_eq_mul,n] at total
  refine le_trans (card_le_card ?_) (show (L.biUnion P).card ≤ 1224 from total)
  rintro ⟨p,q⟩ h
  obtain ⟨pq,ap,aq,ne,eq,sz⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp pq
  have pp := (mem_filter.mp hp).1
  have qq := (mem_filter.mp hq).1
  refine mem_biUnion.mpr ⟨p ∩ q,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨inter_subset_left.trans (mem_powersetCard.mp pp).1,sz⟩,
    singleton_subset_iff.mpr (mem_inter.mpr ⟨ap,aq⟩)⟩,?_⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨pp,inter_subset_left⟩,
    mem_filter.mpr ⟨qq,inter_subset_right⟩⟩,ne.symm,eq.symm⟩

/-- The radii in this finite set account for the full ordered energy. -/
def energyCertificate (X : Finset ℝ²) : Prop :=
  ∃ R : Finset ℝ, (∀ x ∈ X, (∑ s ∈ R, deg X s x) = 630) ∧
    18068580 + 1076 * deficit X ≤ 56 * ∑ x ∈ X, ∑ s ∈ R, deg X s x * deg X s x

/- The sum is over bad apexes of face-clean sets. Each such apex
counts at most once within a given set, even with several collisions. -/
set_option maxHeartbeats 3600000 in
theorem apex_budget_full (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    212454 + 25 * deficit X ≤ 2 * (facesOK X).card ∧
    2 * (∑ Y ∈ facesOK X, (Y.filter (atApex X Y)).card) + 16 * deficit X ≤ 758574 ∧
    (∀ z ∈ X, ((facesOK X).filter (fun Y => atApex X Y z)).card ≤ 10251) ∧
    ((¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) →
      2 * (∑ Y ∈ facesOK X, (Y.filter (atApex X Y)).card) + 89 * deficit X ≤
        6 * (facesOK X).card + 75924 ∧ energyCertificate X) := by
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have df : deficit X = ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    unfold deficit pairs
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    rw [same _ (mem_filter.mp h1).1 _ (mem_filter.mp h2).1]
  let bad := (X.powersetCard 4).filter (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²)))
  have badSub : bad ⊆ X.powersetCard 4 := filter_subset _ _
  have sub : ((X.powersetCard 5).filter (fun Y => ¬ ∃ Q ∈ bad, Q ⊆ Y)) ⊆ facesOK X := by
    intro Y hY
    obtain ⟨hy,no⟩ := mem_filter.mp hY
    have yx := (mem_powersetCard.mp hy).1
    refine mem_filter.mpr ⟨hy,?_⟩
    intro Q qy q4 T tq U uq t3 u3 ne s ts us
    have inj : Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²)) := by
      by_contra h
      exact no ⟨Q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨qy.trans yx,q4⟩,h⟩,qy⟩
    exact ne (inj (mem_powersetCard.mpr ⟨tq,t3⟩) (mem_powersetCard.mpr ⟨uq,u3⟩)
      (((track _ (tq.trans (qy.trans yx)) t3 s).mpr ts).trans
        ((track _ (uq.trans (qy.trans yx)) u3 s).mpr us).symm))
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ Q ∈ bad, Q ⊆ Y)
  rw [card_powersetCard,size,show Nat.choose 37 5 = 435897 by decide] at parts
  have shadow := shadow_budget X bad size badSub
  have low := adj_lower4 X c
  have up := OMA.DenseManyDefH1.adj_upper_def X c size cap
  rw [← df] at up
  have count := card_le_card sub
  unfold bad at parts shadow count
  refine ⟨by omega,?_⟩
  let Ea := fun a => (facesOK X).filter (fun Y => atApex X Y a)
  have clean : ∀ Y ∈ facesOK X, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3,
      g ≠ h → c g = c h → (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col sz sub
    obtain ⟨r,gr,hr⟩ := (same g hg h hh).mpr col.symm
    exact (mem_filter.mp hY).2 _ sub sz _ subset_union_left _ subset_union_right
      (mem_powersetCard.mp hg).2 (mem_powersetCard.mp hh).2 ne r gr hr
  have vba : ∀ a ∈ X,
      let G := (X.powersetCard 3).filter (a ∈ ·)
      let Aa := ∑ g ∈ G, (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card
      let Sa := ∑ g ∈ G, ((G.filter (fun q => c q = c g)).card - 1)
      let tria := (G.filter (fun g => 2 ≤ (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
        Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
        c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
      2 * (Ea a).card + 3 * Aa ≤ Sa + 1260 + 2 * tria + 4 * Ia ∧
      2 * (Ea a).card ≤ 10710 + 8 * Aa ∧
      2 * (Ea a).card ≤ 10710 + 7 * Aa + 2 * tria + 4 * Ia := by
    intro a ha
    have pick (Y) (hy : Y ∈ Ea a) : ∃ p q, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ p ∩ q = {a} ∧ p ∪ q = Y := by
      obtain ⟨p,hp,q,hq,eq,inter,un⟩ := (mem_filter.mp hy).2
      exact ⟨p,q,hp,hq,((same _ hp _ hq).mp eq).symm,inter,un⟩
    choose! p q pair using pick
    exact vertex_bound_all X c size cap ha (Ea a) p q pair
      (fun Y hy => clean Y (mem_filter.mp hy).1)
  have sumA_eq : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card =
      2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
    have step (a : ℝ²) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
          (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
        (fun v2ₑ v3ₑ => a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter (fun v3ₑ => a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)).card = 0 := by
        apply sum_eq_zero; intro g hg
        apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl; intro g _
      congr 1; ext x; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
    rw [← sum_filter_add_sum_filter_not (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)]
    have hz : ∑ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => ¬ (x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)),
        (X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card = 0 := by
      apply sum_eq_zero; intro x hx
      apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro a _ h
      exact (mem_filter.mp hx).2 ⟨Ne.symm h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2⟩
    rw [hz, add_zero, card_eq_sum_ones, mul_sum]
    apply sum_congr rfl; intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have hfx : X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2) = x.1 ∩ x.2 := by
      ext z; simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩⟩
    rw [hfx, int, mul_one]
  have total := sum_le_sum fun a ha => (vba a ha).2.1
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size] at total
  rw [sumA_eq] at total
  have swap : (∑ a ∈ X, (Ea a).card) = ∑ Y ∈ facesOK X, (Y.filter (atApex X Y)).card := by
    unfold Ea
    rw [exchange X (facesOK X) (fun a Y => atApex X Y a)]
    apply sum_congr rfl
    intro Y hy
    have yx := (mem_powersetCard.mp (mem_filter.mp hy).1).1
    congr 1
    ext a
    simp only [mem_filter]
    exact ⟨fun e => ⟨apex_mem e.2,e.2⟩,fun e => ⟨yx e.1,e.2⟩⟩
  rw [swap] at total
  refine ⟨by omega,?_,?_⟩
  · intro a ha
    have cost := (vba a ha).2.1
    have totalCost := site_adjacency size ha c cap
    dsimp only at totalCost
    change (Ea a).card ≤ 10251
    omega
  intro none
  -- As in RadiusEnergy.shared_lens, charge four-cycles to multiply bad
  -- four-sets. Here the left side counts every blocked site of every clean Y.
  have hhyp := RadiusEnergy.at_most_eighteen gp none
  let P := ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
    OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card
  have Meq : ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card =
      ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
    congr 1; apply filter_congr; intro Q hQ
    have qx := (mem_powersetCard.mp hQ).1
    have e : ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) =
        ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
      apply filter_congr; intro x hx
      obtain ⟨h1, h2⟩ := mem_product.mp hx
      obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
      obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
      rw [same x.1 (mem_powersetCard.mpr ⟨s1.trans qx, c1⟩) x.2 (mem_powersetCard.mpr ⟨s2.trans qx, c2⟩)]
    rw [e]
  have Ieq : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card) =
      ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card := by
    apply sum_congr rfl; intro a ha; congr 1; apply filter_congr; intro Q hQ
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
    have tri : ∀ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} → ∀ x y : ℝ²,
        x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → y ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → x ≠ y →
        ∀ r, (OnCircleOfRadius {a, x, y} r ↔ c {a, x, y} = r) := by
      intro b₁ b₂ b₃ b₄ hQe x y hx hy xy r
      rw [← hQe] at hx hy
      have ax : a ≠ x := fun e => notMem_erase a X (e ▸ QX hx)
      have ay : a ≠ y := fun e => notMem_erase a X (e ▸ QX hy)
      have T3 : ({a, x, y} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩
      have TX : ({a, x, y} : Finset ℝ²) ⊆ X := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha
        · exact erase_subset a X (QX hx)
        · exact erase_subset a X (QX hy)
      exact (track _ TX T3 r).symm
    constructor
    · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
      exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mp h1,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mp h2,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mp h3,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mp h4⟩
    · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
      exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mpr h1,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mpr h2,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mpr h3,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mpr h4⟩
  have hPM : P ≤ ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card :=
    Meq ▸ fan_le_M X gp
  have hIP : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card) ≤ 14 * P :=
    Ieq ▸ fan_incidences_le_14P X gp hhyp
  have sumT : ∑ a ∈ X, (((X.powersetCard 3).filter (a ∈ ·)).filter (fun g =>
      2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
      ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤
      16 * ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter
        (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c cap)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl; intro a _; rw [filter_filter]
  have tighter := sum_le_sum fun a ha => (vba a ha).2.2
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, size] at tighter
  rw [swap, sumA_eq] at tighter
  constructor
  · omega
  -- Recover the full energy before selecting a single radius.
  rcases radius_energy X c size cap P hPM hIP with
      ⟨Y, yx, sy, injective⟩ | hS
  · exfalso
    apply none
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)
  · rw [← df] at hS
    let R := (X.powersetCard 3).image c
    let S := fun a => (X.powersetCard 3).filter (a ∈ ·)
    let F := fun a r => (S a).filter fun U => c U = r
    let d := fun a r => (F a r).card
    have maps (a) : Set.MapsTo c (↑(S a)) (↑R) :=
      fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
    have inc (a) (ha : a ∈ X) : ∑ r ∈ R, d a r = 630 := by
      exact (card_eq_sum_card_fiberwise (maps a)).symm.trans (Gv_card X size ha)
    have score (a) (ha : a ∈ X) :
        (∑ T ∈ S a, (d a (c T) - 1)) + 630 = ∑ r ∈ R, d a r * d a r := by
      have add : ∑ T ∈ S a, (d a (c T) - 1 + 1) = ∑ T ∈ S a, d a (c T) := by
        apply sum_congr rfl
        intro T ht
        exact Nat.sub_add_cancel (card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,rfl⟩⟩)
      rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, show (S a).card = 630 from Gv_card X size ha] at add
      rw [add, ← sum_fiberwise_of_maps_to (maps a)]
      apply sum_congr rfl
      intro r _
      calc
        _ = ∑ _T ∈ F a r, d a r := sum_congr rfl fun T ht => congrArg (d a) (mem_filter.mp ht).2
        _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
    have high : 18068580 + 1076 * deficit X ≤ 56 * ∑ x ∈ X, ∑ r ∈ R, d x r * d x r := by
      rw [← sum_congr rfl score, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, size]
      change 16763220 + 1076 * deficit X ≤ 56 * ∑ a ∈ X, ∑ T ∈ S a, (d a (c T) - 1) at hS
      omega
    have sameDeg (x : ℝ²) (s : ℝ) : deg X s x = d x s := by
      unfold deg fan d F S
      congr 1
      apply filter_congr
      intro T ht
      obtain ⟨tx,t3⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
      exact (track T tx t3 s).symm
    refine ⟨R,?_,?_⟩
    · intro x hx
      simp only [sameDeg]
      exact inc x hx
    · simp only [sameDeg]
      exact high

theorem apex_budget (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    212454 + 25 * deficit X ≤ 2 * (facesOK X).card ∧
    2 * (∑ Y ∈ facesOK X, (Y.filter (atApex X Y)).card) + 16 * deficit X ≤ 758574 := by
  obtain ⟨m,s,_⟩ := apex_budget_full size gp
  exact ⟨m,s⟩

/-- All faces are clean, both endpoints of B are free, and at least
k sites in all are free. Only the remaining sites can witness a collision. -/
def candidates (X B : Finset ℝ²) (k : ℕ) :=
  (facesOK X).filter fun Y => B ⊆ freeSites X Y ∧ k ≤ (freeSites X Y).card

lemma candidate_count (X : Finset ℝ²) (k : ℕ) :
    (∑ B ∈ X.powersetCard 2, (candidates X B k).card) =
      ∑ Y ∈ facesOK X, if k ≤ (freeSites X Y).card then (freeSites X Y).card.choose 2 else 0 := by
  unfold candidates
  rw [exchange (X.powersetCard 2) (facesOK X)
    (fun B Y => B ⊆ freeSites X Y ∧ k ≤ (freeSites X Y).card)]
  refine sum_congr rfl fun Y hy => ?_
  have sub : freeSites X Y ⊆ X :=
    (filter_subset _ _).trans (mem_powersetCard.mp (mem_filter.mp hy).1).1
  by_cases h : k ≤ (freeSites X Y).card
  · simp only [h,and_true,if_true,restrict_below X _ sub,card_powersetCard]
  · simp [h]

/-- Count chord/extension incidences. On a five-set with g free
vertices the two lower bounds are g - 1 and 3(g - 2), respectively. -/
theorem base_budget (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    45621 + 58 * deficit X ≤ ∑ B ∈ X.powersetCard 2, (candidates X B 2).card ∧
    273 * deficit X ≤ 363636 + 2 * ∑ B ∈ X.powersetCard 2, (candidates X B 3).card := by
  obtain ⟨many,small⟩ := apex_budget size gp
  have point (Y) (hy : Y ∈ facesOK X) :
      4 ≤ (Y.filter (atApex X Y)).card +
        (if 2 ≤ (freeSites X Y).card then (freeSites X Y).card.choose 2 else 0) ∧
      9 ≤ 3 * (Y.filter (atApex X Y)).card +
        (if 3 ≤ (freeSites X Y).card then (freeSites X Y).card.choose 2 else 0) := by
    have sy := (mem_powersetCard.mp (mem_filter.mp hy).1).2
    have eq : (Y.filter (atApex X Y)).card + (freeSites X Y).card = 5 :=
      (card_filter_add_card_filter_not (s := Y) (atApex X Y)).trans sy
    have fin : ∀ i : Fin 6,
        4 ≤ (5 - i.val) + (if 2 ≤ i.val then i.val.choose 2 else 0) ∧
        9 ≤ 3 * (5 - i.val) + (if 3 ≤ i.val then i.val.choose 2 else 0) := by decide
    have e : (Y.filter (atApex X Y)).card = 5 - (freeSites X Y).card := by omega
    rw [e]
    exact fin ⟨(freeSites X Y).card,by omega⟩
  have two := sum_le_sum fun Y h => (point Y h).1
  have three := sum_le_sum fun Y h => (point Y h).2
  rw [sum_const,smul_eq_mul,sum_add_distrib,← candidate_count X 2] at two
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← candidate_count X 3] at three
  omega

/-- At least 69 different extensions of one chord, or at least 242
in the saturated range. There are at most nine comparisons per set. -/
theorem nine_checks (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    ∃ B ∈ X.powersetCard 2,
      45621 + 58 * deficit X ≤ 666 * (candidates X B 2).card ∧
      69 ≤ (candidates X B 2).card ∧ (1992 ≤ deficit X → 242 ≤ (candidates X B 2).card) := by
  have n : (X.powersetCard 2).card = 666 := by rw [card_powersetCard,size]; decide
  obtain ⟨B,hb,maxi⟩ := exists_max_image (X.powersetCard 2) (fun B => (candidates X B 2).card)
    (card_pos.mp (by omega))
  have h := (base_budget size gp).1.trans (sum_le_sum maxi)
  rw [sum_const,smul_eq_mul,n] at h
  exact ⟨B,hb,h,by omega,by omega⟩

/-- A third free site reduces the nine comparisons to at most six. -/
theorem six_checks (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (high : 1992 ≤ deficit X) :
    ∃ B ∈ X.powersetCard 2, 136 ≤ (candidates X B 3).card := by
  have h := (base_budget size gp).2
  by_contra! small
  have cost := sum_le_sum fun B hb => Nat.le_of_lt_succ (small B hb)
  rw [sum_const,smul_eq_mul,card_powersetCard,size,show Nat.choose 37 2 = 666 by decide] at cost
  omega

/-- Any remaining equality covers all five sites and has exactly one
common vertex. At each such vertex only the three partitions of the other
four sites into two pairs need to be compared. -/
theorem remaining_collision {B Y : Finset ℝ²} {k : ℕ}
    (hy : Y ∈ candidates X B k) :
    B ⊆ Y ∧ (Y \ freeSites X Y).card ≤ 5 - k ∧
    (HasDistinctCircumradii Y ↔ ∀ a ∈ Y \ freeSites X Y, ¬ atApex X Y a) := by
  obtain ⟨ok,sub,hk⟩ := mem_filter.mp hy
  obtain ⟨hy5,clean⟩ := mem_filter.mp ok
  obtain ⟨yx,sz⟩ := mem_powersetCard.mp hy5
  have fy : freeSites X Y ⊆ Y := filter_subset _ _
  refine ⟨sub.trans fy,by rw [card_sdiff_of_subset fy,sz]; omega,?_⟩
  constructor
  · intro distinct a _ h
    obtain ⟨p,hp,q,hq,⟨s,ps,qs⟩,inter,un⟩ := h
    have pc := (mem_powersetCard.mp hp).2
    have qc := (mem_powersetCard.mp hq).2
    have ne : p ≠ q := by
      intro same
      rw [same,inter_self] at inter
      rw [inter,card_singleton] at qc
      omega
    exact distinct p (by rw [← un]; exact subset_union_left)
      q (by rw [← un]; exact subset_union_right) pc qc ne s ps qs
  · intro none p py q qy pc qc ne s ps qs
    have un : p ∪ q ⊆ Y := union_subset py qy
    have up := card_le_card un
    have total := card_union_add_card_inter p q
    have high : (p ∪ q).card > 3 := by
      by_contra! low
      have ep := eq_of_subset_of_card_le (subset_union_left (s₁ := p) (s₂ := q)) (by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (ep.trans eq.symm)
    by_cases four : (p ∪ q).card = 4
    · exact clean _ un four _ subset_union_left _ subset_union_right pc qc ne s ps qs
    obtain ⟨a,ha⟩ := card_eq_one.mp (show (p ∩ q).card = 1 by omega)
    have h : atApex X Y a := ⟨p,mem_powersetCard.mpr ⟨py.trans yx,pc⟩,
      q,mem_powersetCard.mpr ⟨qy.trans yx,qc⟩,⟨s,ps,qs⟩,ha,
      eq_of_subset_of_card_le un (by omega)⟩
    exact none a (mem_sdiff.mpr ⟨apex_mem h,fun e => (mem_filter.mp e).2 h⟩) h


/-- Choose one free chord endpoint u. For each possible common apex a
there are exactly three choices of the third vertex z on the u-side.
The other triangle is forced. -/
def passes (Y S : Finset ℝ²) (u : ℝ²) : Prop :=
  ∀ a ∈ Y \ S, ∀ z ∈ (Y.erase a).erase u, ∀ s,
    OnCircleOfRadius {a,u,z} s → ¬ OnCircleOfRadius (Y \ {u,z}) s

lemma split_at_endpoint {Y p q : Finset ℝ²} {u x : ℝ²} {s : ℝ}
    (pc : p.card = 3) (inter : p ∩ q = {x}) (un : p ∪ q = Y)
    (up : u ∈ p) (ux : u ≠ x) (ps : OnCircleOfRadius p s) (qs : OnCircleOfRadius q s) :
    ∃ z ∈ (Y.erase x).erase u, OnCircleOfRadius {x,u,z} s ∧ OnCircleOfRadius (Y \ {u,z}) s := by
  have xp : x ∈ p ∧ x ∈ q := mem_inter.mp (show x ∈ p ∩ q by rw [inter]; simp)
  have sub : ({x,u} : Finset ℝ²) ⊆ p := insert_subset xp.1 (singleton_subset_iff.mpr up)
  have sz : (p \ {x,u}).card = 1 := by rw [card_sdiff_of_subset sub,pc,card_pair ux.symm]
  obtain ⟨z,hz⟩ := card_eq_one.mp sz
  obtain ⟨zp,zn⟩ := mem_sdiff.mp (show z ∈ p \ {x,u} by rw [hz]; simp)
  simp only [mem_insert,mem_singleton,not_or] at zn
  have pe : p = {x,u,z} := by
    have e := sdiff_union_of_subset sub
    rw [hz] at e
    rw [← e]
    ext t
    simp only [mem_union,mem_singleton,mem_insert]
    tauto
  have disj (w : ℝ²) (wp : w ∈ p) (wx : w ≠ x) : w ∉ q := fun wq =>
    wx (mem_singleton.mp (inter ▸ (show w ∈ p ∩ q from mem_inter.mpr ⟨wp,wq⟩)))
  have uq := disj u up ux
  have zq := disj z zp zn.1
  have qe : Y \ {u,z} = q := by
    rw [← un,pe]
    ext t
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨(h | h),hn⟩
      · rcases h with rfl | h
        · exact xp.2
        · exact (hn h).elim
      · exact h
    · intro ht
      refine ⟨Or.inr ht,?_⟩
      rintro (rfl | rfl)
      · exact uq ht
      · exact zq ht
  have zy : z ∈ Y := by rw [← un]; exact mem_union.mpr (Or.inl zp)
  exact ⟨z,mem_erase.mpr ⟨zn.2,mem_erase.mpr ⟨zn.1,zy⟩⟩,pe ▸ ps,qe.symm ▸ qs⟩

/-- Fix in advance k certified sites, including the two endpoints. -/
lemma select_sites {B Y : Finset ℝ²} {k : ℕ} (hy : Y ∈ candidates X B k) (hk : B.card ≤ k) :
    ∃ S, B ⊆ S ∧ S ⊆ freeSites X Y ∧ S.card = k :=
  exists_subsuperset_card_eq (mem_filter.mp hy).2.1 hk (mem_filter.mp hy).2.2

theorem passes_iff {B Y S : Finset ℝ²} {k : ℕ} {u : ℝ²}
    (hy : Y ∈ candidates X B k) (sf : S ⊆ freeSites X Y) (hu : u ∈ S) :
    passes Y S u ↔ HasDistinctCircumradii Y := by
  have uf := sf hu
  have uy := (mem_filter.mp uf).1
  have sz := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  constructor
  · intro h
    apply (remaining_collision hy).2.2.mpr
    intro x hx blocked
    have ux : u ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ uf)
    obtain ⟨p,hp,q,hq,⟨s,ps,qs⟩,inter,un⟩ := blocked
    have e : ∃ z ∈ (Y.erase x).erase u, OnCircleOfRadius {x,u,z} s ∧
        OnCircleOfRadius (Y \ {u,z}) s := by
      rcases mem_union.mp (show u ∈ p ∪ q by rw [un]; exact uy) with up|uq
      · exact split_at_endpoint (mem_powersetCard.mp hp).2 inter un up ux ps qs
      · rw [inter_comm] at inter
        rw [union_comm] at un
        exact split_at_endpoint (mem_powersetCard.mp hq).2 inter un uq ux qs ps
    obtain ⟨z,hz,zs,other⟩ := e
    exact h x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun m => (mem_sdiff.mp hx).2 (sf m)⟩) z hz s zs other
  · intro h x hx z hz s zs other
    obtain ⟨xy,xf⟩ := mem_sdiff.mp hx
    have xu : x ≠ u := fun e => xf (e.symm ▸ hu)
    obtain ⟨zu,zx,zy⟩ := (show z ≠ u ∧ z ≠ x ∧ z ∈ Y by simpa only [mem_erase] using hz)
    have sub : ({u,z} : Finset ℝ²) ⊆ Y := insert_subset uy (singleton_subset_iff.mpr zy)
    have left : ({x,u,z} : Finset ℝ²).card = 3 := by simp [xu,zx.symm,zu.symm]
    have right : (Y \ {u,z}).card = 3 := by rw [card_sdiff_of_subset sub,sz,card_pair zu.symm]
    have ne : ({x,u,z} : Finset ℝ²) ≠ Y \ {u,z} := by
      intro e
      have inside : u ∈ Y \ {u,z} := by rw [← e]; simp
      exact (mem_sdiff.mp inside).2 (by simp)
    exact h _ (insert_subset xy sub) _ sdiff_subset left right ne s zs other

theorem remaining_count {B Y S : Finset ℝ²} {k : ℕ} {u : ℝ²}
    (hy : Y ∈ candidates X B k) (sf : S ⊆ freeSites X Y) (hu : u ∈ S) (sk : S.card = k) :
    (∑ a ∈ Y \ S, ((Y.erase a).erase u).card) = 3 * (5 - k) := by
  have uf := sf hu
  have uy := (mem_filter.mp uf).1
  have sz := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  have count (a) (ha : a ∈ Y \ S) : ((Y.erase a).erase u).card = 3 := by
    obtain ⟨ay,af⟩ := mem_sdiff.mp ha
    have ua : u ≠ a := fun e => af (e ▸ hu)
    rw [card_erase_of_mem (mem_erase.mpr ⟨ua,uy⟩),card_erase_of_mem ay,sz]
  rw [sum_congr rfl count,sum_const,smul_eq_mul,mul_comm]
  rw [card_sdiff_of_subset (sf.trans (filter_subset _ _)),sz,sk]


/- Outside selection. Count sets, not choices of endpoints. In a
counterexample every member of facesOK has at least one blocked site. -/
def available (X : Finset ℝ²) (k : ℕ) :=
  (facesOK X).filter fun Y => k ≤ (freeSites X Y).card

def outside (X B : Finset ℝ²) (k : ℕ) :=
  (available X k).filter fun Y => ¬ B ⊆ Y

lemma blocked_site {Y : Finset ℝ²} (hy : Y ∈ facesOK X)
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z) :
    0 < (Y.filter (atApex X Y)).card := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hy).1
  have ready : Y ∈ candidates X ∅ 0 := mem_filter.mpr ⟨hy,empty_subset _,Nat.zero_le _⟩
  by_contra! no
  refine none ⟨Y,sub,sz,(remaining_collision ready).2.2.mpr ?_⟩
  intro a ha block
  have hit := card_pos.mpr (show (Y.filter (atApex X Y)).Nonempty from
    ⟨a,mem_filter.mpr ⟨(mem_sdiff.mp ha).1,block⟩⟩)
  omega

/-- A clean five-set contributes once even with many free vertices.
The cost of a set with only one (respectively two) free sites is at
least four (respectively three) blocked sites. -/
theorem available_budget (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z) :
    22755 + 19 * deficit X ≤ (available X 2).card ∧
    89 * deficit X ≤ 75924 + 4 * (available X 3).card := by
  obtain ⟨many,_,_,bound⟩ := apex_budget_full size gp
  have tight := (bound none).1
  have point (Y) (hy : Y ∈ facesOK X) :
      4 ≤ (Y.filter (atApex X Y)).card + 3 * (if 2 ≤ (freeSites X Y).card then 1 else 0) ∧
      3 ≤ (Y.filter (atApex X Y)).card + 2 * (if 3 ≤ (freeSites X Y).card then 1 else 0) := by
    have eq : (Y.filter (atApex X Y)).card + (freeSites X Y).card = 5 :=
      (card_filter_add_card_filter_not (s := Y) (atApex X Y)).trans
        (mem_powersetCard.mp (mem_filter.mp hy).1).2
    have := blocked_site hy none
    constructor <;> split <;> omega
  have pairs := sum_le_sum fun Y hy => (point Y hy).1
  have triples := sum_le_sum fun Y hy => (point Y hy).2
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← card_filter] at pairs triples
  unfold available
  omega

lemma outside_loss (B : Finset ℝ²) (k : ℕ) :
    (available X k).card ≤ (outside X B k).card +
      ((X.powersetCard 5).filter (B ⊆ ·)).card := by
  have sub : ((available X k).filter (B ⊆ ·)) ⊆ (X.powersetCard 5).filter (B ⊆ ·) := by
    intro Y hY
    obtain ⟨h,b⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,b⟩
  have h := card_le_card sub
  have e := card_filter_add_card_filter_not (s := available X k) (B ⊆ ·)
  unfold outside
  omega

/-- Exclude a prescribed pair, including the two hubs if desired. The sets
counted here can contain at most one of the prescribed sites. -/
theorem outside_budget (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    {B : Finset ℝ²} (hb : B ∈ X.powersetCard 2) :
    16210 + 19 * deficit X ≤ (outside X B 2).card ∧
    89 * deficit X ≤ 102104 + 4 * (outside X B 3).card := by
  obtain ⟨sub,n⟩ := mem_powersetCard.mp hb
  have cost : ((X.powersetCard 5).filter (B ⊆ ·)).card = 6545 := by
    rw [card_filter_powersetCard_subset _ _ _ sub (by omega),size,n]
    decide
  have before := available_budget size gp none
  have l := outside_loss (X := X) B 2
  have r := outside_loss (X := X) B 3
  omega

/-- In the saturated range even deleting one specified site leaves
many five-sets with all faces clean and at least two free sites. -/
theorem omit_site (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (high : 1992 ≤ deficit X) (ha : a ∈ X) :
    1698 ≤ (outside X {a} 2).card := by
  have cost : ((X.powersetCard 5).filter ({a} ⊆ ·)).card = 58905 := by
    rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),size,card_singleton]
    decide
  have before := (available_budget size gp none).1
  have lost := outside_loss (X := X) {a} 2
  omega

/-- Only the k certified sites are removed from the comparison list.
There is no restriction that any particular point belong to Y. -/
theorem outside_obstruction {B Y : Finset ℝ²} {k : ℕ}
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (hy : Y ∈ outside X B k) :
    Y ⊆ X ∧ Y.card = 5 ∧ ¬ B ⊆ Y ∧
    ∃ S ⊆ freeSites X Y, S.card = k ∧ ∀ u ∈ S,
      (∑ a ∈ Y \ S, ((Y.erase a).erase u).card) = 3 * (5 - k) ∧
      ∃ a ∈ Y \ S, ∃ z ∈ (Y.erase a).erase u, ∃ s,
        OnCircleOfRadius {a,u,z} s ∧ OnCircleOfRadius (Y \ {u,z}) s := by
  obtain ⟨h,avoid⟩ := mem_filter.mp hy
  obtain ⟨ok,free⟩ := mem_filter.mp h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp ok).1
  have ready : Y ∈ candidates X ∅ k := mem_filter.mpr ⟨ok,empty_subset _,free⟩
  obtain ⟨S,_,sf,sk⟩ := select_sites ready (by simp)
  refine ⟨sub,sz,avoid,S,sf,sk,?_⟩
  intro u hu
  refine ⟨remaining_count ready sf hu sk,?_⟩
  by_contra absent
  apply none
  refine ⟨Y,sub,sz,(passes_iff ready sf hu).mp ?_⟩
  exact fun a ha z hz s e f => absent ⟨a,ha,z,hz,s,e,f⟩

/-- A numerical alternative for a counterexample. The two-site conclusion
holds outside every prescribed pair, including the pair of dense hubs. -/
theorem outside_split (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z) :
    (∀ B ∈ X.powersetCard 2, 16210 + 19 * deficit X ≤ (outside X B 2).card ∧
      (1148 ≤ deficit X → 17 ≤ (outside X B 3).card)) ∧
    ((deficit X ≤ 1332 ∧ 5772 ≤ (closedTriangles X).card ∧
      ∃ B ∈ X.powersetCard 2, 26 ≤ (tips X B).card) ∨
     (1334 ≤ deficit X ∧ ∀ B ∈ X.powersetCard 2, 4156 ≤ (outside X B 3).card)) := by
  constructor
  · intro B hb
    obtain ⟨l,r⟩ := outside_budget size gp none hb
    exact ⟨l,by omega⟩
  by_cases low : deficit X ≤ 1332
  · have inc := (incidence_bound size gp).1
    refine Or.inl ⟨low,by omega,?_⟩
    by_contra! few
    have small := sum_le_sum fun B hb => Nat.le_of_lt_succ (few B hb)
    rw [tip_sum,sum_const,smul_eq_mul,card_powersetCard,size,show Nat.choose 37 2 = 666 by decide] at small
    omega
  · have even := even_deficit X
    rw [Nat.even_iff] at even
    refine Or.inr ⟨by omega,?_⟩
    intro B hb
    have := (outside_budget size gp none hb).2
    omega

/-- Test the concentration scenario after deleting one prescribed vertex.
Any set of sites hitting all remaining clean five-sets by apex collisions
must have at least five members, or seven in the saturated range. -/
theorem spread_after_delete (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) {S : Finset ℝ²} (sx : S ⊆ X)
    (hit : ∀ Y ∈ facesOK X, a ∉ Y → ∃ z ∈ S, atApex X Y z) :
    94644 + 25 * deficit X ≤ 20502 * S.card ∧
    5 ≤ S.card ∧ (1992 ≤ deficit X → 7 ≤ S.card) := by
  obtain ⟨many,_,cap,_⟩ := apex_budget_full size gp
  let E := fun z => (facesOK X).filter fun Y => atApex X Y z
  let U := (X.powersetCard 5).filter ({a} ⊆ ·)
  have cost : U.card = 58905 := by
    unfold U
    rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),size,card_singleton]
    decide
  have cover : facesOK X ⊆ U ∪ S.biUnion E := by
    intro Y hy
    by_cases h : a ∈ Y
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_filter.mp hy).1,singleton_subset_iff.mpr h⟩))
    obtain ⟨z,hz,blocked⟩ := hit Y hy h
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,blocked⟩⟩))
  have union := (card_le_card cover).trans (card_union_le _ _)
  have sum : (S.biUnion E).card ≤ ∑ z ∈ S, 10251 :=
    (card_biUnion_le).trans (sum_le_sum fun z hz => cap z (sx hz))
  rw [sum_const,smul_eq_mul] at sum
  omega

/-- The set of actual collision sites outside one deleted point. -/
def activeAfter (X : Finset ℝ²) (u : ℝ²) :=
  X.filter fun z => ∃ Y ∈ facesOK X, u ∉ Y ∧ atApex X Y z

theorem outside_spread (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z) (ha : a ∈ X) :
    5 ≤ (activeAfter X a).card ∧ (1992 ≤ deficit X → 7 ≤ (activeAfter X a).card) := by
  have cover (Y) (hy : Y ∈ facesOK X) (absent : a ∉ Y) :
      ∃ z ∈ activeAfter X a, atApex X Y z := by
    obtain ⟨z,hz⟩ := card_pos.mp (blocked_site hy none)
    obtain ⟨zy,hz⟩ := mem_filter.mp hz
    have zx := (mem_powersetCard.mp (mem_filter.mp hy).1).1 zy
    exact ⟨z,mem_filter.mpr ⟨zx,Y,hy,absent,hz⟩,hz⟩
  exact (spread_after_delete size gp ha (filter_subset _ _) cover).2


/-- The union of two distinct triangles in one fan. Taking images
automatically identifies the two orders, and may overcount by including
four-sets. This is sufficient for an upper bound. -/
def footprint (X : Finset ℝ²) (r : ℝ) (S : Finset ℝ²) :=
  S.biUnion fun x => ((fan X r x).powersetCard 2).image (fun Q => Q.biUnion id)

theorem footprint_bound (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (_ha : a ∈ X) (_hb : b ∈ X) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    {S : Finset ℝ²} (sub : S ⊆ X) :
    (footprint X r S).card ≤ 66 * S.card + 1128 := by
  have point (x) (hx : x ∈ S) :
      (((fan X r x).powersetCard 2).image (fun Q => Q.biUnion id)).card ≤
        66 + (if x = a then 564 else 0) + (if x = b then 564 else 0) := by
    refine card_image_le.trans ?_
    rw [card_powersetCard]
    by_cases h : 13 ≤ deg X r x
    · have lim : (fan X r x).card.choose 2 ≤ 630 :=
        (Nat.choose_le_choose 2 (cap (r := r) size gp (sub hx))).trans (by decide)
      rcases two x (sub hx) h with e|e <;> split_ifs <;> omega
    · have lim : (fan X r x).card.choose 2 ≤ 66 :=
        (Nat.choose_le_choose 2 (Nat.le_of_lt_succ (Nat.lt_of_not_ge h))).trans (by decide)
      omega
  have bound := card_biUnion_le.trans (sum_le_sum point)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq'] at bound
  unfold footprint
  split_ifs at bound <;> omega

/-- A collision away from the charged radius is still a pair of actual
triangles. Its union determines the unique candidate it can eliminate. -/
def differentAt (X Y : Finset ℝ²) (r : ℝ) (x : ℝ²) : Prop :=
  ∃ p ∈ X.powersetCard 3, ∃ q ∈ X.powersetCard 3,
    p ∩ q = {x} ∧ p ∪ q = Y ∧
    ∃ s ≠ r, OnCircleOfRadius p s ∧ OnCircleOfRadius q s

lemma different_of_not_mem {Y S : Finset ℝ²} {x : ℝ²}
    (block : atApex X Y x) (xs : x ∈ S) (skip : Y ∉ footprint X r S) :
    differentAt X Y r x := by
  obtain ⟨p,hp,q,hq,⟨s,ps,qs⟩,inter,un⟩ := block
  refine ⟨p,hp,q,hq,inter,un,s,?_,ps,qs⟩
  rintro rfl
  apply skip
  have ne : p ≠ q := by
    intro e
    rw [e,inter_self] at inter
    have qc := (mem_powersetCard.mp hq).2
    rw [inter,card_singleton] at qc
    omega
  have xboth := mem_inter.mp (show x ∈ p ∩ q by rw [inter]; simp)
  refine mem_biUnion.mpr ⟨x,xs,mem_image.mpr ⟨{p,q},mem_powersetCard.mpr
    ⟨insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,xboth.1⟩,ps⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,xboth.2⟩,qs⟩)),card_pair ne⟩,?_⟩⟩
  simpa using un

/-- In the upper branch no single two-hub radius can cover the outside
family. All survivors of this deletion have a witness at another radius. -/
theorem high_other_radius (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (ha : a ∈ X) (hb : b ∈ X) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    (high : 1332 < deficit X) {B : Finset ℝ²} (base : B ∈ X.powersetCard 2) :
    let U := outside X B 3 \ footprint X r X
    586 ≤ U.card ∧ 89 * deficit X ≤ 116384 + 4 * U.card ∧
    ∀ Y ∈ U, ∃ x ∈ Y, differentAt X Y r x := by
  intro U
  have cost := footprint_bound size gp ha hb two (show X ⊆ X from le_rfl)
  rw [size] at cost
  have budget := (outside_budget size gp none base).2
  have ev := even_deficit X
  rw [Nat.even_iff] at ev
  have loss : (outside X B 3).card - (footprint X r X).card ≤ U.card := le_card_sdiff _ _
  refine ⟨by omega,by omega,?_⟩
  intro Y hy
  obtain ⟨out,skip⟩ := mem_sdiff.mp hy
  have ok := (mem_filter.mp (mem_filter.mp out).1).1
  obtain ⟨x,hx⟩ := card_pos.mp (blocked_site ok none)
  obtain ⟨xy,block⟩ := mem_filter.mp hx
  exact ⟨x,xy,different_of_not_mem block ((mem_powersetCard.mp (mem_filter.mp ok).1).1 xy) skip⟩


/-- Remove every set with any collision outside W and every set
generated by two triangles of radius r at a site of W. -/
def confined (X B W : Finset ℝ²) (r : ℝ) :=
  ((outside X B 0) \ ((X \ W).biUnion fun x => (facesOK X).filter fun Y => atApex X Y x))
    \ footprint X r W

theorem confined_budget (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    {B W : Finset ℝ²} (base : B ∈ X.powersetCard 2) (sub : W ⊆ X) :
    20370 * W.card + 25 * deficit X ≤ 561466 + 2 * (confined X B W r).card := by
  obtain ⟨many,_,cap,_⟩ := apex_budget_full size gp
  have loss := outside_loss (X := X) B 0
  have zero : available X 0 = facesOK X := by simp [available]
  obtain ⟨bx,bn⟩ := mem_powersetCard.mp base
  rw [zero,card_filter_powersetCard_subset _ _ _ bx (by omega),size,bn,
    show Nat.choose (37 - 2) (5 - 2) = 6545 by decide] at loss
  let L := (X \ W).biUnion fun x => (facesOK X).filter fun Y => atApex X Y x
  have c : L.card ≤ ∑ _x ∈ X \ W, 10251 :=
    card_biUnion_le.trans (sum_le_sum fun x hx => cap x (mem_sdiff.mp hx).1)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,size] at c
  have before := le_card_sdiff L (outside X B 0)
  have after : (outside X B 0 \ L).card - (footprint X r W).card ≤
      (confined X B W r).card := le_card_sdiff _ _
  have fp := footprint_bound size gp ha hb two sub
  have lim := card_le_card sub
  omega

theorem confined_obstruction (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    {B W Y : Finset ℝ²} (hy : Y ∈ confined X B W r) :
    Y ∈ facesOK X ∧ ¬ B ⊆ Y ∧ (∃ x ∈ Y, atApex X Y x) ∧
      ∀ x, atApex X Y x → x ∈ W ∧ differentAt X Y r x := by
  obtain ⟨prev,skip⟩ := mem_sdiff.mp hy
  obtain ⟨out,avoid⟩ := mem_sdiff.mp prev
  obtain ⟨ready,missing⟩ := mem_filter.mp out
  have ok := (mem_filter.mp ready).1
  obtain ⟨x,hx⟩ := card_pos.mp (blocked_site ok none)
  refine ⟨ok,missing,⟨x,mem_filter.mp hx⟩,?_⟩
  intro z hz
  have zw : z ∈ W := by
    by_contra zw
    have zx := (mem_powersetCard.mp (mem_filter.mp ok).1).1 (apex_mem hz)
    exact avoid (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨zx,zw⟩,mem_filter.mpr ⟨ok,hz⟩⟩)
  exact ⟨zw,different_of_not_mem hz zw skip⟩

/-- A maximum chord carries enough fully matched tips to trap *all*
the blocking sites of many distinct outside five-sets. -/
theorem low_inside_tips (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b)
    (low : deficit X ≤ 1332) :
    ∃ B ∈ X.powersetCard 2, 26 ≤ (tips X B).card ∧
      7104 ≤ deficit X + 222 * (tips X B).card ∧
      727 ≤ (confined X B (tips X B) r).card := by
  have n : (X.powersetCard 2).card = 666 := by rw [card_powersetCard,size]; decide
  obtain ⟨B,base,maxi⟩ := exists_max_image (X.powersetCard 2) (fun B => (tips X B).card)
    (card_pos.mp (by omega))
  have total := sum_le_sum maxi
  rw [tip_sum,sum_const,smul_eq_mul,n] at total
  have inc := (incidence_bound size gp).1
  have sub : tips X B ⊆ X := (filter_subset _ _).trans sdiff_subset
  have count := confined_budget size gp ha hb two base sub
  exact ⟨B,base,by omega,by omega,by omega⟩

/-- Edges of the collision graph on triangles, excluding r. Keep only
edges whose union is a five-set with all four-faces clean. -/
def adjacent (X : Finset ℝ²) (r : ℝ) (p q : Finset ℝ²) : Prop :=
  p ∪ q ∈ facesOK X ∧ (p ∩ q).card = 1 ∧
    ∃ s ≠ r, OnCircleOfRadius p s ∧ OnCircleOfRadius q s

def partners (X : Finset ℝ²) (r : ℝ) (p : Finset ℝ²) :=
  (X.powersetCard 3).filter fun q => adjacent X r p q


/-- Account for the triangles used by the removed radius. They cannot
serve as vertices of any edge in the remaining graph. -/
theorem radius_cost (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) :
    2 * (footprint X r X).card ≤
      33 * ((X.powersetCard 3).filter fun p => OnCircleOfRadius p r).card + 1728 := by
  let V := (X.powersetCard 3).filter fun p => OnCircleOfRadius p r
  let J := fun x => ((fan X r x).powersetCard 2).image (fun Q => Q.biUnion id)
  have count : ∑ x ∈ X, deg X r x = 3 * V.card := by
    rw [← count_hits (show V ⊆ X.powersetCard 3 from filter_subset _ _)]
    apply sum_congr rfl
    intro x _
    unfold deg fan hits V
    rw [filter_filter,filter_filter]
    simp only [and_comm]
  have point (x) (hx : x ∈ X) : 2 * (J x).card ≤ 11 * deg X r x +
      (if x = a then 864 else 0) + (if x = b then 864 else 0) := by
    have d : deg X r x ≤ 36 := cap size gp hx
    have h : (J x).card ≤ (deg X r x).choose 2 :=
      card_image_le.trans (le_of_eq (card_powersetCard _ _))
    have t : ∀ i : Fin 37, 2 * i.val.choose 2 ≤ 11*i.val + 864 ∧
        (i.val ≤ 12 → 2 * i.val.choose 2 ≤ 11*i.val) := by decide
    have e : 2 * (deg X r x).choose 2 ≤ 11 * deg X r x + 864 ∧
        (deg X r x ≤ 12 → 2 * (deg X r x).choose 2 ≤ 11 * deg X r x) :=
      t ⟨deg X r x,by omega⟩
    by_cases h13 : 13 ≤ deg X r x
    · rcases two x hx h13 with ex|ex <;> rw [if_pos ex] <;> omega
    · have := e.2 (by omega)
      omega
  have cost := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,count,sum_ite_eq',if_pos ha,if_pos hb] at cost
  have sub : (footprint X r X).card ≤ ∑ x ∈ X, (J x).card := card_biUnion_le
  change 2 * (footprint X r X).card ≤ 33 * V.card + 1728
  omega

/-- Different five-sets require different graph edges. Both orientations
are counted. In particular a large star really occurs at one triangle. -/
theorem collision_star (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (ha : a ∈ X) (hb : b ∈ X) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) :
    205314 + 25 * deficit X ≤ (∑ p ∈ X.powersetCard 3, (partners X r p).card) ∧
    ∃ p ∈ X.powersetCard 3, 27 ≤ (partners X r p).card ∧
      (1332 < deficit X → 32 ≤ (partners X r p).card ∧
        (1992 ≤ deficit X → 34 ≤ (partners X r p).card)) := by
  let U := facesOK X \ footprint X r X
  let T := X.powersetCard 3
  let G := (T ×ˢ T).filter fun e => adjacent X r e.1 e.2
  let f := fun e : Finset ℝ² × Finset ℝ² => e.1 ∪ e.2
  have twice (Y) (hy : Y ∈ U) : 2 ≤ (G.filter fun e => f e = Y).card := by
    obtain ⟨ok,skip⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx⟩ := card_pos.mp (blocked_site ok none)
    obtain ⟨xy,block⟩ := mem_filter.mp hx
    have xx := (mem_powersetCard.mp (mem_filter.mp ok).1).1 xy
    obtain ⟨p,hp,q,hq,inter,un,s,sr,ps,qs⟩ := different_of_not_mem block xx skip
    have ne : (p,q) ≠ (q,p) := by
      intro e
      have same : p = q := congrArg Prod.fst e
      rw [same,inter_self] at inter
      have qc := (mem_powersetCard.mp hq).2
      rw [inter,card_singleton] at qc
      omega
    have pq : adjacent X r p q := ⟨un.symm ▸ ok,by rw [inter,card_singleton],s,sr,ps,qs⟩
    have qp : adjacent X r q p := by
      unfold adjacent
      rw [union_comm,inter_comm]
      exact ⟨pq.1,pq.2.1,s,sr,qs,ps⟩
    refine (le_of_eq (card_pair ne).symm).trans ?_
    exact card_le_card (insert_subset (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,pq⟩,un⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,qp⟩,(union_comm q p).trans un⟩)))
  have count := sum_le_sum twice
  rw [sum_const,smul_eq_mul,exchange U G (fun Y e => f e = Y)] at count
  have one (e) (_he : e ∈ G) : (U.filter fun Y => f e = Y).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun _ h _ k => (mem_filter.mp h).2.symm.trans (mem_filter.mp k).2
  have upper := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_one] at upper
  have ng : G.card = ∑ p ∈ T, (partners X r p).card := card_filter_prod T T (adjacent X r)
  have cost := footprint_bound size gp ha hb two (show X ⊆ X from le_rfl)
  rw [size] at cost
  have lower := (apex_budget size gp).1
  have loss : (facesOK X).card - (footprint X r X).card ≤ U.card := le_card_sdiff _ _
  have n : T.card = 7770 := by unfold T; rw [card_powersetCard,size]; decide
  obtain ⟨p,hp,maxi⟩ := exists_max_image T (fun t => (partners X r t).card) (card_pos.mp (by omega))
  have avg := sum_le_sum maxi
  rw [sum_const,smul_eq_mul,n] at avg
  have total : 205314 + 25 * deficit X ≤ ∑ t ∈ T, (partners X r t).card := by omega

  have rem : 1332 < deficit X → 32 ≤ (partners X r p).card ∧
      (1992 ≤ deficit X → 34 ≤ (partners X r p).card) := by
    intro high
    let V := T.filter fun t => OnCircleOfRadius t r
    have paid : 2 * (footprint X r X).card ≤ 33 * V.card + 1728 :=
      radius_cost size gp ha hb two
    obtain ⟨c,track,_⟩ := Erdos827RefinedGeo.radius_coloring X gp
    have nil (t) (ht : t ∈ V) : (partners X r t).card = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro q _ adj
      obtain ⟨_,_,s,sr,ts,_⟩ := adj
      obtain ⟨ht,tr⟩ := mem_filter.mp ht
      obtain ⟨tx,sz⟩ := mem_powersetCard.mp ht
      exact sr (((track t tx sz s).mpr ts).symm.trans ((track t tx sz r).mpr tr))
    have cut (m : ℕ) (lim : (partners X r p).card ≤ m) :
        G.card ≤ (7770 - V.card) * m := by
      have sub : V ⊆ T := filter_subset _ _
      have h := sum_le_sum (s := T \ V) fun t ht => (maxi t (mem_sdiff.mp ht).1).trans lim
      rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,n] at h
      rw [ng,← sum_sdiff sub,sum_eq_zero nil,add_zero]
      exact h
    have sz : V.card ≤ 7770 := (card_le_card (show V ⊆ T from filter_subset _ _)).trans n.le
    constructor
    · by_contra! few
      have := cut 31 (by omega)
      omega
    · intro huge
      by_contra! few
      have := cut 33 (by omega)
      omega
  exact ⟨total,p,hp,by omega,rem⟩

/-- Pairs of a site and a dense radius, excluding the given H2 radius.
The bound concerns the full coloring, independently of which witnesses
are used to block particular five-sets. -/
theorem further_dense (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (ha : a ∈ X) (hb : b ∈ X) (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) :
    ∃ R : Finset ℝ,
      let H := fun x => R.filter (fun s => s ≠ r ∧ 13 ≤ deg X s x)
      48 ≤ ∑ x ∈ X, (H x).card ∧
      (1332 < deficit X → 78 ≤ ∑ x ∈ X, (H x).card) ∧
      ∃ x ∈ X, 2 ≤ (H x).card ∧ (1332 < deficit X → 3 ≤ (H x).card) := by
  obtain ⟨R,inc,energy⟩ := ((apex_budget_full size gp).2.2.2 none).2
  let H := fun x => R.filter (fun s => s ≠ r ∧ 13 ≤ deg X s x)
  have row (x) (hx : x ∈ X) :
      (∑ s ∈ R, deg X s x * deg X s x) ≤ 12 * 630 + 864 * (H x).card +
        (if x = a then 864 else 0) + (if x = b then 864 else 0) := by
    have cost (s : ℝ) (_hs : s ∈ R) :
        deg X s x * deg X s x ≤ 12 * deg X s x +
          864 * (if s ≠ r ∧ 13 ≤ deg X s x then 1 else 0) +
          (if s = r then (if x = a then 864 else 0) + (if x = b then 864 else 0) else 0) := by
      have limit : deg X s x ≤ 36 := cap (r := s) size gp hx
      have t : ∀ i : Fin 37, i.val * i.val ≤ 12 * i.val + 864 ∧
          (i.val < 13 → i.val * i.val ≤ 12 * i.val) := by decide
      have e : deg X s x * deg X s x ≤ 12 * deg X s x + 864 ∧
          (deg X s x < 13 → deg X s x * deg X s x ≤ 12 * deg X s x) :=
        t ⟨deg X s x,by omega⟩
      by_cases high : 13 ≤ deg X s x
      · by_cases sr : s = r
        · subst s
          rw [if_pos (rfl : r = r)]
          rcases two x hx high with ex|ex <;> rw [if_pos ex] <;> omega
        · rw [if_pos ⟨sr,high⟩,if_neg sr]
          omega
      · exact e.2 (by omega) |>.trans (by omega)
    have sum := sum_le_sum cost
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,inc x hx,← mul_sum,← card_filter,
      sum_ite_eq'] at sum
    unfold H
    split_ifs at sum ⊢ <;> omega
  have up := sum_le_sum row
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,sum_ite_eq',if_pos ha,if_pos hb] at up
  obtain ⟨x,hx,maxi⟩ := exists_max_image X (fun y => (H y).card) (card_pos.mp (by omega))
  have avg := sum_le_sum maxi
  rw [sum_const,smul_eq_mul,size] at avg
  refine ⟨R,?_⟩
  change 48 ≤ ∑ y ∈ X, (H y).card ∧ (1332 < deficit X → 78 ≤ ∑ y ∈ X, (H y).card) ∧
    ∃ y ∈ X, 2 ≤ (H y).card ∧ (1332 < deficit X → 3 ≤ (H y).card)
  exact ⟨by omega,by omega,x,hx,by omega,by omega⟩

/-- A positive column with at least three dense sites. The pair is chosen
with a common neighborhood, as required by the first reduction case. -/
def thirdSite (X : Finset ℝ²) (Q : ℕ) : Prop :=
  ∃ s, positive X s Q ∧ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧
    13 ≤ deg X s a ∧ 13 ≤ deg X s b ∧ 5 ≤ (common X s a b).card ∧
    ∃ z ∈ X, z ≠ a ∧ z ≠ b ∧ 13 ≤ deg X s z

/-- A column with the geometry of H2, at the specified energy threshold. -/
def doubleLens (X : Finset ℝ²) (s : ℝ) (Q : ℕ) : Prop :=
  positive X s Q ∧ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧
    13 ≤ deg X s a ∧ 13 ≤ deg X s b ∧ 12 ≤ (common X s a b).card ∧
    ∀ z ∈ X, 13 ≤ deg X s z → z = a ∨ z = b

lemma classify_radius (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (gain : positive X r D) (noThree : ¬ thirdSite X D) : doubleLens X r D := by
  let p := fun (a x : ℝ²) => ((fan X r a).filter fun T => x ∈ T ∧ x ≠ a).card
  have bound (a) (ha : a ∈ X) (x) (hx : x ∈ X) :
      p a x ≤ 2 ∧ p a x ≤ deg X r x := by
    by_cases eq : a = x
    · subst x
      simp [p]
    have eq' : p a x = hits (fan X r a) x := by simp [p,hits,Ne.symm eq]
    rw [eq']
    exact ⟨two_hits gp ha hx eq,hits_le (X := X) (r := r) (a := a) (b := a) subset_union_left x⟩
  have count (a) (_ : a ∈ X) : ∑ x ∈ X, p a x = 2 * deg X r a := by
    unfold p
    rw [exchange X (fan X r a) (fun x T => x ∈ T ∧ x ≠ a)]
    have each (T) (ht : T ∈ fan X r a) :
        (X.filter fun x => x ∈ T ∧ x ≠ a).card = 2 := by
      obtain ⟨sub,k⟩ := mem_powersetCard.mp (fan_sub X r a ht)
      have ai := (mem_filter.mp (mem_filter.mp ht).1).2
      have eq : (X.filter fun x => x ∈ T ∧ x ≠ a) = T.erase a := by
        ext x
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨sub h.2,h.2,h.1⟩⟩
      rw [eq,card_erase_of_mem ai,k]
    rw [sum_congr rfl each,sum_const,Nat.nsmul_eq_mul,mul_comm]
  have lim : ∀ x ∈ X, deg X r x ≤ 36 := fun _ hx => cap size gp hx
  have self : ∀ a ∈ X, p a a = 0 := by simp [p]
  have pos : 180 * (∑ x ∈ X, deg X r x) < ∑ x ∈ X, weight (deg X r x) := by
    simpa only [one_mul] using scale_gain gain (u := 180) (v := 1) (by decide) (by omega)
  obtain ⟨a,ha,b,hb,ne,da,db,five⟩ :=
    CircumradiusProfile.lens_column X (deg X r) p size lim self bound count pos
  have two (z) (hz : z ∈ X) (dz : 13 ≤ deg X r z) : z = a ∨ z = b := by
    by_contra! other
    exact noThree ⟨r,gain,a,ha,b,hb,ne,da,db,five,z,hz,other.1,other.2,dz⟩
  exact ⟨gain,a,ha,b,hb,ne,da,db,CircumradiusProfile.twelve_of_two X (deg X r) p
    size lim self bound count pos a b ha hb ne da db two,two⟩

/-- Bound the absolute excess, so that several radii can be charged at once.
The union of the two fans loses at most two triangles at the common chord. -/
lemma double_excess (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (lens : doubleLens X r D) (u w c l B : ℕ)
    (tax : ∀ i : Fin 13, weight i.val + w * min i.val 4 ≤ u * i.val)
    (hub : ∀ i : Fin 37, 13 ≤ i.val → weight i.val + l ≤ (u + 2*w)*i.val + c)
    (cost : 2*c + 6*w ≤ B + 2*l) :
    (∑ x ∈ X, weight (deg X r x)) ≤ u * (∑ x ∈ X, deg X r x) + B := by
  obtain ⟨_,a,ha,b,hb,ne,da,db,_,two⟩ := lens
  let U := fan X r a ∪ fan X r b
  have sub : U ⊆ X.powersetCard 3 := union_subset (fan_sub _ _ _) (fan_sub _ _ _)
  have hle (x : ℝ²) : hits U x ≤ deg X r x := hits_le (a := a) (b := b) le_rfl x
  have site (x) (hx : x ∈ X) (dx : 13 ≤ deg X r x) :
      weight (deg X r x) + w * hits U x + l ≤ u * deg X r x + 3 * (w * deg X r x) + c := by
    have lim : deg X r x ≤ 36 := cap size gp hx
    have h : weight (deg X r x) + l ≤ (u + 2*w)*deg X r x + c :=
      hub ⟨deg X r x,Nat.lt_succ_of_le lim⟩ dx
    rw [add_mul,mul_assoc] at h
    have := Nat.mul_le_mul_left w (hle x)
    omega
  have row (x) (hx : x ∈ X) :
      weight (deg X r x) + w * hits U x + (if x = a then l else 0) + (if x = b then l else 0) ≤
        u * deg X r x + (if x = a then 3 * (w * deg X r a) + c else 0) +
          (if x = b then 3 * (w * deg X r b) + c else 0) := by
    by_cases xa : x = a
    · subst x
      have := site a ha da
      simp only [if_neg ne,if_true]
      omega
    by_cases xb : x = b
    · subst x
      have := site b hb db
      simp only [if_neg ne.symm,if_true]
      omega
    have low : deg X r x < 13 := lt_of_not_ge (fun h => (two x hx h).elim xa xb)
    have four : hits U x ≤ 4 := by
      unfold hits U
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add (two_hits gp ha hx (Ne.symm xa)) (two_hits gp hb hx (Ne.symm xb)))
    simp only [if_neg xa,if_neg xb,add_zero]
    exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_left w (le_min (hle x) four))).trans
      (tax ⟨deg X r x,low⟩)
  have small : (fan X r a ∩ fan X r b).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (two_hits (r := r) gp ha hb ne)
    intro T ht
    obtain ⟨left,right⟩ := mem_inter.mp ht
    exact mem_filter.mpr ⟨left,(mem_filter.mp (mem_filter.mp right).1).2⟩
  have big : deg X r a + deg X r b ≤ U.card + 2 := by
    have h : U.card + (fan X r a ∩ fan X r b).card = deg X r a + deg X r b :=
      card_union_add_card_inter _ _
    omega
  have both := Nat.mul_le_mul_left w big
  rw [mul_add,mul_add,mul_comm w 2] at both
  have total := sum_le_sum row
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos ha,if_pos hb,count_hits sub] at total
  rw [mul_left_comm w 3] at total
  omega

/-- The original sum of squares and the unavoidable loss at every site give
a lower bound on the number of distinct radii above any threshold Q. -/
theorem radius_supply (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (Q u w c l B n : ℕ)
    (base : 23310*u ≤ 4196711 + 249*Q)
    (tax : ∀ i : Fin 13, weight i.val + w * min i.val 4 ≤ u * i.val)
    (hub : ∀ i : Fin 37, 13 ≤ i.val → weight i.val + l ≤ (u + 2*w)*i.val + c)
    (cost : 2*c + 6*w ≤ B + 2*l)
    (room : 56 * (4196711 + 249*Q + B*n) <
      13 * (18068580 + 1076 * deficit X) + 56*2220) :
    thirdSite X Q ∨ ∃ S : Finset ℝ, n < S.card ∧ ∀ s ∈ S, doubleLens X s Q := by
  by_cases tri : thirdSite X Q
  · exact Or.inl tri
  obtain ⟨R,inc,energy⟩ := ((apex_budget_full size gp).2.2.2 none).2
  let S := R.filter fun s => positive X s Q
  have many (s) (hs : s ∈ S) : doubleLens X s Q :=
    classify_radius size gp (mem_filter.mp hs).2 tri
  refine Or.inr ⟨S,?_,many⟩
  by_contra! few
  have col (s) (hs : s ∈ R) :
      23310 * (∑ x ∈ X, weight (deg X s x)) ≤
        (4196711 + 249*Q) * (∑ x ∈ X, deg X s x) +
        23310 * (B * if positive X s Q then 1 else 0) := by
    by_cases high : positive X s Q
    · rw [if_pos high,mul_one]
      have h := double_excess size gp (many s (mem_filter.mpr ⟨hs,high⟩)) u w c l B tax hub cost
      apply (Nat.mul_le_mul_left 23310 h).trans
      rw [mul_add,← mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ base) le_rfl
    · rw [if_neg high,mul_zero,mul_zero,add_zero]
      exact le_of_not_gt high
  have upper := sum_le_sum col
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← card_filter,
    sum_comm,sum_comm (s := R),sum_congr rfl inc,sum_const,smul_eq_mul,size] at upper
  change 23310 * _ ≤ (4196711 + 249*Q) * (37*630) + 23310 * (B * S.card) at upper
  have lo := sum_le_sum fun x hx => CircumradiusProfile.loss_sum R
    (fun s => deg X s x) (inc x hx)
  simp only [sum_const,smul_eq_mul,size] at lo
  simp only [weight,sum_add_distrib,← mul_sum] at upper
  have := Nat.mul_le_mul_left B few
  omega

/-- At the actual deficit threshold the upper end of A either activates
H1 or requires at least three distinct saturated pairs of fans. -/
theorem saturated_supply (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (high : 1992 ≤ deficit X) :
    thirdSite X (deficit X) ∨ ∃ S : Finset ℝ, 3 ≤ S.card ∧ ∀ s ∈ S,
      doubleLens X s (deficit X) ∧ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧
        deg X s a = 36 ∧ deg X s b = 36 ∧ (common X s a b).card = 35 := by
  rcases radius_supply size gp none (deficit X) 201 135 0 108 594 2
    (by omega) (by decide) (by decide) (by decide) (by omega) with h|⟨S,n,many⟩
  · exact Or.inl h
  refine Or.inr ⟨S,n,fun s hs => ⟨many s hs,?_⟩⟩
  obtain ⟨gain,a,ha,b,hb,ne,da,db,_,two⟩ := many s hs
  obtain ⟨fa,fb⟩ := saturated size gp ha hb ne da db gain two high
  exact ⟨a,ha,b,hb,ne,fa,fb,all_shared size gp ha hb ne fa fb⟩

/-- The top three even deficit values force an H1 witness somewhere
in the coloring, even though the specified H2 radius itself has only two hubs. -/
theorem top_third (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (high : 2054 ≤ deficit X) : thirdSite X (deficit X) := by
  have tri : thirdSite X (deficit X + 6) := by
    rcases radius_supply size gp none (deficit X + 6) 201 135 0 108 594 0
      (by omega) (by decide) (by decide) (by decide) (by omega) with h|⟨S,n,many⟩
    · exact h
    obtain ⟨s,hs⟩ := card_pos.mp n
    obtain ⟨gain,a,ha,b,hb,ne,da,db,_,two⟩ := many s hs
    have := (high_profile size gp ha hb ne da db gain two (by omega)).1
    omega
  obtain ⟨s,gain,sites⟩ := tri
  exact ⟨s,(Nat.mul_le_mul_right _ (by omega : 4196711 + 249 * deficit X ≤
    4196711 + 249 * (deficit X + 6))).trans_lt gain,sites⟩

/-- A light vertex with at least three different triangles from the two
fans is common. With four, both chord multiplicities are maximal. -/
def fullOverlap (X : Finset ℝ²) (r : ℝ) (a b : ℝ²) :=
  (common X r a b).filter fun x =>
    hits (fan X r a) x = 2 ∧ hits (fan X r b) x = 2 ∧
    hits (fan X r a ∪ fan X r b) x = 4

lemma overlap_floor (m n i j : ℕ) (dm : 13 ≤ m) (dn : 13 ≤ n)
    (um : m ≤ 36) (un : n ≤ 36)
    (cover : 2*(m+n) ≤ 76 + 2*i)
    (full : 2*(m+n) ≤ 111 + j)
    (price : 510*(m+n) < weight m + weight n + 948 + 176*i)
    (extra : 484*(m+n) < weight m + weight n + 870 + 124*j) :
    27 ≤ i ∧ 21 ≤ j := by
  have table (d : ℕ) (hd : 13 ≤ d) (up : d ≤ 36) :
      weight d + 1512 ≤ 510*d ∧ weight d + 576 ≤ 484*d ∧
      ((weight d + 4263 ≤ 510*d ∧ weight d + 3561 ≤ 484*d) ∨
       (weight d + 12816 ≤ 824*d ∧ weight d + 11880 ≤ 798*d)) := by
    have check : ∀ k : Fin 37, 13 ≤ k.val →
        weight k.val + 1512 ≤ 510*k.val ∧ weight k.val + 576 ≤ 484*k.val ∧
        ((weight k.val + 4263 ≤ 510*k.val ∧ weight k.val + 3561 ≤ 484*k.val) ∨
         (weight k.val + 12816 ≤ 824*k.val ∧ weight k.val + 11880 ≤ 798*k.val)) := by decide
    exact check ⟨d,by omega⟩ hd
  obtain ⟨a1,a2,a3⟩ := table m dm um
  obtain ⟨b1,b2,b3⟩ := table n dn un
  rcases a3 with ⟨_,_⟩|⟨_,_⟩ <;> rcases b3 with ⟨_,_⟩|⟨_,_⟩ <;> omega

/- At the A threshold, pay separately for a third and a fourth hit.
Shared triangles through a and b are counted only once throughout. -/
set_option maxHeartbeats 1200000 in
theorem high_overlap (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b) (gain : positive X r D)
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) (high : 1307 ≤ D) :
    27 ≤ (common X r a b).card ∧ 21 ≤ (fullOverlap X r a b).card := by
  let L := (X.erase a).erase b
  let U := fan X r a ∪ fan X r b
  let A := L.filter fun x => 3 ≤ hits U x
  let F := L.filter fun x => 4 ≤ hits U x
  have n : L.card = 35 := by
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,size]
  have lim (x) (hx : x ∈ L) :
      hits (fan X r a) x ≤ 2 ∧ hits (fan X r b) x ≤ 2 ∧
      hits U x ≤ hits (fan X r a) x + hits (fan X r b) x ∧ deg X r x ≤ 12 := by
    obtain ⟨xb,xa,xm⟩ := (show x ≠ b ∧ x ≠ a ∧ x ∈ X from by simpa only [L,mem_erase] using hx)
    refine ⟨two_hits gp ha xm xa.symm,two_hits gp hb xm xb.symm,?_,?_⟩
    · unfold hits U
      rw [filter_union]
      exact card_union_le _ _
    · exact Nat.le_of_lt_succ (lt_of_not_ge (fun k => (two x xm k).elim xa xb))
  have sub : A ⊆ common X r a b := by
    intro x hx
    obtain ⟨xl,big⟩ := mem_filter.mp hx
    obtain ⟨xb,xa,xm⟩ := (show x ≠ b ∧ x ≠ a ∧ x ∈ X from by simpa only [L,mem_erase] using xl)
    obtain ⟨ca,cb,ab,_⟩ := lim x xl
    have pos : 0 < hits (fan X r a) x ∧ 0 < hits (fan X r b) x := by omega
    exact mem_filter.mpr ⟨xm,by simpa [xa,hits] using pos.1,
      by simpa [xb,hits] using pos.2⟩
  have subF : F ⊆ fullOverlap X r a b := by
    intro x hx
    obtain ⟨xl,big⟩ := mem_filter.mp hx
    obtain ⟨ca,cb,ab,_⟩ := lim x xl
    exact mem_filter.mpr ⟨sub (mem_filter.mpr ⟨xl,by omega⟩),by omega,by omega,show hits U x = 4 by omega⟩
  have hle (x : ℝ²) : hits U x ≤ deg X r x := hits_le (a := a) (b := b) le_rfl x
  have lower : 2*(deg X r a + deg X r b) ≤ (∑ x ∈ L, hits U x) + 6 := by
    have small : (fan X r a ∩ fan X r b).card ≤ 2 := by
      refine le_trans (card_le_card ?_) (two_hits (r := r) gp ha hb ne)
      intro T ht
      obtain ⟨left,right⟩ := mem_inter.mp ht
      exact mem_filter.mpr ⟨left,(mem_filter.mp (mem_filter.mp right).1).2⟩
    have un : U.card + (fan X r a ∩ fan X r b).card = deg X r a + deg X r b :=
      card_union_add_card_inter _ _
    have total := count_hits (show U ⊆ X.powersetCard 3 from union_subset (fan_sub _ _ _) (fan_sub _ _ _))
    rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,hb⟩)] at total
    change hits U a + (hits U b + ∑ x ∈ L, hits U x) = 3 * U.card at total
    have := hle a
    have := hle b
    omega
  have row (x) (hx : x ∈ L) :
      hits U x ≤ 2 + 2*(if 3 ≤ hits U x then 1 else 0) ∧
      hits U x ≤ 3 + (if 4 ≤ hits U x then 1 else 0) ∧
      weight (deg X r x) + 158*hits U x ≤ 194*deg X r x + 176*(if 3 ≤ hits U x then 1 else 0) ∧
      weight (deg X r x) + 145*hits U x ≤ 194*deg X r x + 124*(if 4 ≤ hits U x then 1 else 0) := by
    obtain ⟨ca,cb,ab,low⟩ := lim x hx
    have cost : ∀ d : Fin 13, ∀ z : Fin 5, z.val ≤ d.val →
        z.val ≤ 2 + 2*(if 3 ≤ z.val then 1 else 0) ∧
        z.val ≤ 3 + (if 4 ≤ z.val then 1 else 0) ∧
        weight d.val + 158*z.val ≤ 194*d.val + 176*(if 3 ≤ z.val then 1 else 0) ∧
        weight d.val + 145*z.val ≤ 194*d.val + 124*(if 4 ≤ z.val then 1 else 0) := by decide
    exact cost ⟨deg X r x,Nat.lt_succ_of_le low⟩ ⟨hits U x,by omega⟩ (hle x)
  have cover := sum_le_sum fun x hx => (row x hx).1
  have full := sum_le_sum fun x hx => (row x hx).2.1
  have price := sum_le_sum fun x hx => (row x hx).2.2.1
  have extra := sum_le_sum fun x hx => (row x hx).2.2.2
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,← card_filter] at cover full price extra
  have score : 194 * (∑ x ∈ X, deg X r x) < ∑ x ∈ X, weight (deg X r x) := by
    simpa only [one_mul] using scale_gain gain (u := 194) (v := 1) (by decide) (by omega)
  have splitSum (f : ℝ² → ℕ) : (∑ x ∈ X, f x) = f a + (f b + ∑ x ∈ L, f x) := by
    rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,hb⟩)]
  rw [splitSum,splitSum (fun x => weight (deg X r x))] at score
  obtain ⟨hs,hf⟩ := overlap_floor (deg X r a) (deg X r b) A.card F.card da db
    (cap size gp ha) (cap size gp hb) (by unfold A; omega) (by unfold F; omega)
    (by unfold A; omega) (by unfold F; omega)
  exact ⟨hs.trans (card_le_card sub),hf.trans (card_le_card subF)⟩

/-- The two large fans alone already use at least 62 triangles counted
with multiplicity. The 27/21 overlap estimates constrain their locations. -/
theorem high_degree_sum (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b) (gain : positive X r D)
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) (high : 1307 ≤ D) :
    62 ≤ deg X r a + deg X r b := by
  have price := union_price gp ha hb ne two 194 1 114
    (scale_gain gain (by decide) (by omega)) (by decide)
  have point (x) (hx : x ∈ X) (d : 13 ≤ deg X r x) :
      weight (deg X r x) ≤ 422*deg X r x + 1656 ∧
      (weight (deg X r x) + 2415 ≤ 422*deg X r x ∨
        weight (deg X r x) + 11844 ≤ 797*deg X r x) := by
    have up : deg X r x ≤ 36 := cap size gp hx
    have check : ∀ i : Fin 37, 13 ≤ i.val →
        weight i.val ≤ 422*i.val + 1656 ∧
        (weight i.val + 2415 ≤ 422*i.val ∨ weight i.val + 11844 ≤ 797*i.val) := by decide
    exact check ⟨deg X r x,Nat.lt_succ_of_le up⟩ d
  obtain ⟨ha',h⟩ := point a ha da
  obtain ⟨hb',k⟩ := point b hb db
  rcases h with h|h <;> rcases k with k|k <;> omega

/-- Remove the H2 radius and any one other radius, for example the radius
of a selected triangle of the collision graph. -/
theorem supply_away (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (high : 1332 < deficit X) (r t : ℝ) :
    thirdSite X 0 ∨ ∃ S : Finset ℝ, 29 ≤ S.card ∧
      ∀ s ∈ S, s ≠ r ∧ s ≠ t ∧ doubleLens X s 0 := by
  rcases radius_supply size gp none 0 180 72 5184 0 10800 30
    (by decide) (by decide) (by decide) (by decide) (by omega) with h|⟨S,n,many⟩
  · exact Or.inl h
  refine Or.inr ⟨(S.erase r).erase t,?_,?_⟩
  · rw [card_erase_eq_ite,card_erase_eq_ite]
    split_ifs <;> omega
  · intro s hs
    obtain ⟨st,sr,hm⟩ := (show s ≠ t ∧ s ≠ r ∧ s ∈ S from by simpa only [mem_erase] using hs)
    exact ⟨sr,st,many s hm⟩

/-- With a drop of just twelve in the energy parameter, the selected
radius can be avoided while retaining the strong overlap bounds. -/
theorem second_lens (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (high : 1332 < deficit X) (r : ℝ) :
    thirdSite X (deficit X - 12) ∨ ∃ s ≠ r, positive X s (deficit X - 12) ∧
      ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ 13 ≤ deg X s a ∧ 13 ≤ deg X s b ∧
        (∀ z ∈ X, 13 ≤ deg X s z → z = a ∨ z = b) ∧ 62 ≤ deg X s a + deg X s b ∧
        27 ≤ (common X s a b).card ∧ 21 ≤ (fullOverlap X s a b).card := by
  rcases radius_supply size gp none (deficit X - 12) 194 114 1656 0 3996 1
    (by omega) (by decide) (by decide) (by decide) (by omega) with h|⟨S,n,many⟩
  · exact Or.inl h
  obtain ⟨s,hs,sr⟩ : ∃ s ∈ S, s ≠ r := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp n
    by_cases xr : x = r
    · exact ⟨y,hy,xr ▸ ne.symm⟩
    · exact ⟨x,hx,xr⟩
  obtain ⟨gain,a,ha,b,hb,ne,da,db,_,two⟩ := many s hs
  exact Or.inr ⟨s,sr,gain,a,ha,b,hb,ne,da,db,two,
    high_degree_sum size gp ha hb ne da db gain two (by omega),
    high_overlap size gp ha hb ne da db gain two (by omega)⟩

/-- Additional simultaneous constraints in branch A. Only the last two
clauses have the original (unrelaxed) threshold D on other radii. -/
def BranchA (X : Finset ℝ²) (r : ℝ) (a b : ℝ²) (D : ℕ) : Prop :=
  62 ≤ deg X r a + deg X r b ∧ 27 ≤ (common X r a b).card ∧
  21 ≤ (fullOverlap X r a b).card ∧
  (∃ p ∈ X.powersetCard 3, 32 ≤ (partners X r p).card ∧
    (1992 ≤ D → 34 ≤ (partners X r p).card) ∧
    ∃ t ≠ r, OnCircleOfRadius p t ∧
      (thirdSite X 0 ∨ ∃ S : Finset ℝ, 29 ≤ S.card ∧
        ∀ s ∈ S, s ≠ r ∧ s ≠ t ∧ doubleLens X s 0)) ∧
  (thirdSite X (D - 12) ∨ ∃ s ≠ r, positive X s (D - 12) ∧
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ 13 ≤ deg X s u ∧ 13 ≤ deg X s v ∧
      (∀ z ∈ X, 13 ≤ deg X s z → z = u ∨ z = v) ∧ 62 ≤ deg X s u + deg X s v ∧
      27 ≤ (common X s u v).card ∧ 21 ≤ (fullOverlap X s u v).card) ∧
  (1992 ≤ D → thirdSite X D ∨ ∃ S : Finset ℝ, 3 ≤ S.card ∧ ∀ s ∈ S,
    doubleLens X s D ∧ ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      deg X s u = 36 ∧ deg X s v = 36 ∧ (common X s u v).card = 35) ∧
  (2054 ≤ D → thirdSite X D)

theorem branchA_of_failure (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b) (gain : positive X r (deficit X))
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) (high : 1332 < deficit X) :
    BranchA X r a b (deficit X) := by
  obtain ⟨share,four⟩ := high_overlap size gp ha hb ne da db gain two (by omega)
  refine ⟨high_degree_sum size gp ha hb ne da db gain two (by omega),share,four,?_,
    second_lens size gp none high r,saturated_supply size gp none,top_third size gp none⟩
  obtain ⟨p,hp,_,star⟩ := (collision_star size gp none ha hb two).2
  obtain ⟨many,more⟩ := star high
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (partners X r p).card by omega)
  obtain ⟨_,_,t,tr,pt,_⟩ := (mem_filter.mp hq).2
  exact ⟨p,hp,many,more,t,tr,pt,supply_away size gp none high r t⟩

/-- The third dense point guaranteed by the energy argument lives at
a different radius from the specified two-hub column. -/
theorem top_elsewhere (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (two : ∀ z ∈ X, 13 ≤ deg X r z → z = a ∨ z = b)
    (high : 2054 ≤ deficit X) :
    ∃ s ≠ r, positive X s (deficit X) ∧ ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      13 ≤ deg X s u ∧ 13 ≤ deg X s v ∧ 5 ≤ (common X s u v).card ∧
      ∃ z ∈ X, z ≠ u ∧ z ≠ v ∧ 13 ≤ deg X s z := by
  obtain ⟨s,gain,u,hu,v,hv,uv,du,dv,five,z,hz,zu,zv,dz⟩ := top_third size gp none high
  refine ⟨s,?_,gain,u,hu,v,hv,uv,du,dv,five,z,hz,zu,zv,dz⟩
  rintro rfl
  rcases two u hu du with h|h <;> rcases two v hv dv with k|k
  · exact uv (h.trans k.symm)
  · exact (two z hz dz).elim (fun l => zu (l.trans h.symm)) (fun l => zv (l.trans k.symm))
  · exact (two z hz dz).elim (fun l => zv (l.trans k.symm)) (fun l => zu (l.trans h.symm))
  · exact uv (h.trans k.symm)

/-- This bound explicitly assumes a solution of the sibling H1. -/
theorem bound_with_H1 (h1 : H1) (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (poor : ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12)
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z) :
    deficit X ≤ 2052 := by
  have even := even_deficit X
  rw [Nat.even_iff] at even
  by_contra! big
  obtain ⟨s,gain,u,hu,v,hv,uv,du,dv,five,third⟩ := top_third size gp none (by omega)
  exact none (h1 X size gp poor s gain u hu v hv uv du dv five third)

/-- Each of the two exceptional third points on the hub chord may cost
one site. At every other site the four incident triangles are distinct. -/
theorem saturated_overlap (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (fa : deg X r a = 36) (fb : deg X r b = 36) :
    33 ≤ (fullOverlap X r a b).card := by
  apply le_trans (saturation_hits size gp ha hb ne fa fb).2
  apply card_le_card
  intro x hx
  obtain ⟨xl,big⟩ := mem_filter.mp hx
  obtain ⟨xb,xa,xm⟩ := (show x ≠ b ∧ x ≠ a ∧ x ∈ X from by simpa only [mem_erase] using xl)
  have ca := full_fan size gp ha xm xa.symm fa
  have cb := full_fan size gp hb xm xb.symm fb
  have pos : 0 < hits (fan X r a) x ∧ 0 < hits (fan X r b) x := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨xm,by simpa [xa,hits] using pos.1,
    by simpa [xb,hits] using pos.2⟩,ca,cb,le_antisymm ?_ big⟩
  unfold hits
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add ca.le cb.le)

lemma intersect_floor {α : Type*} [DecidableEq α] {Y P Q : Finset α}
    (p : P ⊆ Y) (q : Q ⊆ Y) : P.card + Q.card ≤ Y.card + (P ∩ Q).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset p q)) le_rfl

/-- Intersection with the second strong lens outside the given radius.
The alternative with three sites has the relaxed threshold D - 12. -/
theorem cross_overlap (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b) (gain : positive X r (deficit X))
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) (high : 1332 < deficit X) :
    thirdSite X (deficit X - 12) ∨
    ∃ s ≠ r, doubleLens X s (deficit X - 12) ∧ ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      13 ≤ deg X s u ∧ 13 ≤ deg X s v ∧
      17 ≤ (common X r a b ∩ common X s u v).card ∧
      5 ≤ (fullOverlap X r a b ∩ fullOverlap X s u v).card := by
  rcases second_lens size gp none high r with h|⟨s,sr,gs,u,hu,v,hv,uv,du,dv,limit,_,co,fo⟩
  · exact Or.inl h
  obtain ⟨c,f⟩ := high_overlap size gp ha hb ne da db gain two (by omega)
  have cm (t p q) : common X t p q ⊆ X := filter_subset _ _
  have fm (t p q) : fullOverlap X t p q ⊆ X := (filter_subset _ _).trans (cm t p q)
  have hc := intersect_floor (cm r a b) (cm s u v)
  have hf := intersect_floor (fm r a b) (fm s u v)
  exact Or.inr ⟨s,sr,⟨gs,u,hu,v,hv,uv,du,dv,by omega,limit⟩,u,hu,v,hv,uv,du,dv,by omega,by omega⟩

/-- Three genuinely different radii. The hubs of the other two pairs
are not assumed to agree with the given pair or to be disjoint from it. -/
def saturationTriple (X : Finset ℝ²) (r : ℝ) (a b : ℝ²) (D : ℕ) : Prop :=
  ∃ s ≠ r, ∃ t ≠ r, s ≠ t ∧ doubleLens X s D ∧ doubleLens X t D ∧
    ∃ u ∈ X, ∃ v ∈ X, ∃ y ∈ X, ∃ z ∈ X, u ≠ v ∧ y ≠ z ∧
    deg X r a = 36 ∧ deg X r b = 36 ∧
    deg X s u = 36 ∧ deg X s v = 36 ∧ deg X t y = 36 ∧ deg X t z = 36 ∧
    31 ≤ (common X r a b ∩ common X s u v ∩ common X t y z).card ∧
    25 ≤ (fullOverlap X r a b ∩ fullOverlap X s u v ∩ fullOverlap X t y z).card

/-- The high-deficit alternative at the exact energy threshold. -/
theorem triple_overlap (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (none : ¬ ∃ Z ⊆ X, Z.card = 5 ∧ HasDistinctCircumradii Z)
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
    (da : 13 ≤ deg X r a) (db : 13 ≤ deg X r b) (gain : positive X r (deficit X))
    (two : ∀ x ∈ X, 13 ≤ deg X r x → x = a ∨ x = b) (high : 1992 ≤ deficit X) :
    thirdSite X (deficit X) ∨ saturationTriple X r a b (deficit X) := by
  rcases saturated_supply size gp none high with h|⟨S,n,many⟩
  · exact Or.inl h
  have cut : 1 < (S.erase r).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp cut
  obtain ⟨sr,sm⟩ := mem_erase.mp hs
  obtain ⟨tr,tm⟩ := mem_erase.mp ht
  obtain ⟨ls,u,hu,v,hv,uv,fu,fv,cs⟩ := many s sm
  obtain ⟨lt',y,hy,z,hz,yz,fy,fz,ct⟩ := many t tm
  obtain ⟨fa,fb⟩ := saturated size gp ha hb ne da db gain two high
  have cr := all_shared size gp ha hb ne fa fb
  have fr := saturated_overlap size gp ha hb ne fa fb
  have fs := saturated_overlap size gp hu hv uv fu fv
  have ft := saturated_overlap size gp hy hz yz fy fz
  have cm (w p q) : common X w p q ⊆ X := filter_subset _ _
  have fm (w p q) : fullOverlap X w p q ⊆ X := (filter_subset _ _).trans (cm w p q)
  have floor3 {P Q R : Finset ℝ²} (p : P ⊆ X) (q : Q ⊆ X) (e : R ⊆ X) :
      P.card + Q.card + R.card ≤ 74 + (P ∩ Q ∩ R).card := by
    have c1 := intersect_floor p q
    have c2 := intersect_floor (show P ∩ Q ⊆ X from (inter_subset_left : P ∩ Q ⊆ P).trans p) e
    omega
  refine Or.inr ⟨s,sr,t,tr,st,ls,lt',u,hu,v,hv,y,hy,z,hz,uv,yz,fa,fb,fu,fv,fy,fz,?_,?_⟩
  · have := floor3 (cm r a b) (cm s u v) (cm t y z)
    omega
  · have := floor3 (fm r a b) (fm s u v) (fm t y z)
    omega

/-- General position makes the centre injective on triples of fixed radius. -/
lemma centres_injective (gp : InGeneralPosition (X : Set ℝ²))
    {T U : Finset ℝ²} (ht : T ∈ X.powersetCard 3) (hu : U ∈ X.powersetCard 3)
    {p q : ℝ²} (hp : ∀ x ∈ T, dist x p = r) (hq : ∀ x ∈ U, dist x q = r)
    (eq : p = q) : T = U := by
  subst q
  obtain ⟨tx,tn⟩ := mem_powersetCard.mp ht
  obtain ⟨ux,un⟩ := mem_powersetCard.mp hu
  have bound : (T ∪ U).card ≤ 3 := by
    by_contra! high
    obtain ⟨S,sub,n⟩ := exists_subset_card_eq (show 4 ≤ (T ∪ U).card by omega)
    apply gp.2 (S : Set ℝ²)
    · intro w hw
      exact (union_subset tx ux) (sub hw)
    · rw [Set.ncard_coe_finset,n]
    · refine ⟨p,r,fun x hx => ?_⟩
      exact (mem_union.mp (sub hx)).elim (hp x) (hq x)
  exact (eq_of_subset_of_card_le (show T ⊆ T ∪ U from subset_union_left) (by omega)).trans
    (eq_of_subset_of_card_le (show U ⊆ T ∪ U from subset_union_right) (by omega)).symm

/-- An actual fan chord, including both circle centres and strict disk membership. -/
lemma chord_centres (gp : InGeneralPosition (X : Set ℝ²)) {x : ℝ²} (ax : a ≠ x)
    (two : hits (fan X r a) x = 2) :
    ∃ p q : ℝ², p ≠ q ∧ dist a p = r ∧ dist a q = r ∧ dist x p = r ∧ dist x q = r ∧
      p + q = a + x ∧ dist a x < 2*r ∧
      ∀ o ∈ ({p,q} : Finset ℝ²), ∃ T ∈ (fan X r a).filter (x ∈ ·), ∀ y ∈ T, dist y o = r := by
  obtain ⟨T,hT,U,hU,tu⟩ := one_lt_card.mp (show 1 < ((fan X r a).filter (x ∈ ·)).card by
    unfold hits at two
    omega)
  obtain ⟨ft,xt⟩ := mem_filter.mp hT
  obtain ⟨fu,xu⟩ := mem_filter.mp hU
  obtain ⟨at',p,hp⟩ := mem_filter.mp ft
  obtain ⟨au,q,hq⟩ := mem_filter.mp fu
  have pq : p ≠ q := fun eq => tu (centres_injective gp (fan_sub X r a ft) (fan_sub X r a fu) hp hq eq)
  have ap := hp a (mem_filter.mp at').2
  have aq := hq a (mem_filter.mp au).2
  have xp := hp x xt
  have xq := hq x xu
  refine ⟨p,q,pq,ap,aq,xp,xq,(DiskIncidences.chord_sum ax pq ap aq xp xq).symm,?_,?_⟩
  · have h := strict_lens (a := a) (b := x) (r := r/2) pq
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · intro o ho
    rcases mem_insert.mp ho with eq|eq
    · subst o
      exact ⟨T,hT,hp⟩
    · have oq := mem_singleton.mp eq
      subst o
      exact ⟨U,hU,hq⟩

/-- Binary fan intersections at a four-hit site. No common edge or path is
assumed. The four centres are distinct and their two midpoints are fixed. -/
theorem four_centres (gp : InGeneralPosition (X : Set ℝ²)) {x : ℝ²}
    (hx : x ∈ fullOverlap X r a b) :
    dist a x < 2*r ∧ dist b x < 2*r ∧
    ∃ p q u v : ℝ², ({p,q,u,v} : Finset ℝ²).card = 4 ∧
      p + q = a + x ∧ u + v = b + x ∧
      dist a p = r ∧ dist a q = r ∧ dist b u = r ∧ dist b v = r ∧
      dist x p = r ∧ dist x q = r ∧ dist x u = r ∧ dist x v = r := by
  obtain ⟨co,ca,cb,four⟩ := mem_filter.mp hx
  obtain ⟨_,pa,pb⟩ := mem_filter.mp co
  obtain ⟨_,ta⟩ := card_pos.mp pa
  obtain ⟨_,tb⟩ := card_pos.mp pb
  obtain ⟨p,q,pq,ap,aq,xp,xq,sa,da,wa⟩ := chord_centres gp (mem_filter.mp ta).2.2.symm ca
  obtain ⟨u,v,uv,bu,bv,xu,xv,sb,db,wb⟩ := chord_centres gp (mem_filter.mp tb).2.2.symm cb
  let A := (fan X r a).filter (x ∈ ·)
  let B := (fan X r b).filter (x ∈ ·)
  have empty : (A ∩ B).card = 0 := by
    have total := card_union_add_card_inter A B
    have an : A.card = 2 := ca
    have bn : B.card = 2 := cb
    have un : (A ∪ B).card = 4 := by
      unfold hits at four
      rw [filter_union] at four
      exact four
    omega
  have dis (i) (hi : i ∈ ({p,q} : Finset ℝ²)) (j) (hj : j ∈ ({u,v} : Finset ℝ²)) : i ≠ j := by
    obtain ⟨T,hT,ti⟩ := wa i hi
    obtain ⟨U,hU,uj⟩ := wb j hj
    intro ij
    have eq := centres_injective gp (fan_sub X r a (mem_filter.mp hT).1)
      (fan_sub X r b (mem_filter.mp hU).1) ti uj ij
    subst U
    have pos : 0 < (A ∩ B).card := card_pos.mpr ⟨T,mem_inter.mpr ⟨hT,hU⟩⟩
    omega
  have pu := dis p (by simp) u (by simp)
  have pv := dis p (by simp) v (by simp)
  have qu := dis q (by simp) u (by simp)
  have qv := dis q (by simp) v (by simp)
  refine ⟨da,db,p,q,u,v,?_,sa,sb,ap,aq,bu,bv,xp,xq,xu,xv⟩
  rw [card_insert_of_notMem (by simp [pq,pu,pv]),card_insert_of_notMem (by simp [qu,qv]),card_pair uv]

/-- The remaining selection problem, with the additional necessary conditions
proved here. No other radius is substituted for the one supplied in H2. -/
def Remaining : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  ∀ r : ℝ,
  let D := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  positive X r D →
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 13 ≤ deg X r a → 13 ≤ deg X r b →
  12 ≤ (common X r a b).card → (∀ z ∈ X, 13 ≤ deg X r z → z = a ∨ z = b) →
  49 ≤ deg X r a + deg X r b → D ≤ 2058 → dist a b < 4*r →
  5046 ≤ (closedTriangles X).card → RichChords X →
  (1992 ≤ D → deg X r a = 36 ∧ deg X r b = 36 ∧ (common X r a b).card = 35) →
  (1332 < D → BranchA X r a b D) →
  (1332 < D → thirdSite X (D - 12) ∨
    ∃ s ≠ r, doubleLens X s (D - 12) ∧ ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      13 ≤ deg X s u ∧ 13 ≤ deg X s v ∧
      17 ≤ (common X r a b ∩ common X s u v).card ∧
      5 ≤ (fullOverlap X r a b ∩ fullOverlap X s u v).card) →
  (1992 ≤ D → thirdSite X D ∨ saturationTriple X r a b D) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem h2_iff_remaining : H2 ↔ Remaining := by
  constructor
  · intro h X size gp poor r D gain a ha b hb ne da db twelve two _ _ _ _ _ _ _ _ _
    exact h X size gp poor r gain a ha b hb ne da db twelve two
  · intro h X size gp poor r D F k L C gain a ha b hb ne da db twelve two
    have score : positive X r D := gain
    obtain ⟨budget,many,_⟩ := sharp_profile size gp ha hb ne da db score two
    by_contra none
    apply none
    refine h X size gp poor r gain a ha b hb ne da db twelve two
      (large_pair gp ha hb ne da db score two)
      budget (lens_distance (X := X) twelve) many (rich_chords size gp (by omega)) ?_
      (branchA_of_failure size gp none ha hb ne da db score two)
      (cross_overlap size gp none ha hb ne da db score two)
      (triple_overlap size gp none ha hb ne da db score two)
    intro high
    obtain ⟨fa,fb⟩ := saturated size gp ha hb ne da db score two high
    exact ⟨fa,fb,all_shared size gp ha hb ne fa fb⟩

end LocalH2

#print axioms LocalH2.large_pair
#print axioms LocalH2.deficit_bound
#print axioms LocalH2.saturated
#print axioms LocalH2.low_chord
#print axioms LocalH2.sharp_profile
#print axioms LocalH2.full_fan
#print axioms LocalH2.strict_lens
#print axioms LocalH2.shared_path
#print axioms LocalH2.rich_chords
#print axioms LocalH2.first_selection
#print axioms LocalH2.three_and_six
#print axioms LocalH2.h2_iff_remaining
#print axioms LocalH2.apex_budget
#print axioms LocalH2.base_budget
#print axioms LocalH2.nine_checks
#print axioms LocalH2.six_checks
#print axioms LocalH2.remaining_collision
#print axioms LocalH2.select_sites
#print axioms LocalH2.passes_iff
#print axioms LocalH2.remaining_count
#print axioms LocalH2.apex_budget_full
#print axioms LocalH2.blocked_site
#print axioms LocalH2.available_budget
#print axioms LocalH2.outside_budget
#print axioms LocalH2.outside_obstruction
#print axioms LocalH2.outside_split
#print axioms LocalH2.omit_site
#print axioms LocalH2.spread_after_delete
#print axioms LocalH2.outside_spread
#print axioms LocalH2.site_adjacency
#print axioms LocalH2.footprint_bound
#print axioms LocalH2.high_other_radius
#print axioms LocalH2.confined_budget
#print axioms LocalH2.confined_obstruction
#print axioms LocalH2.low_inside_tips
#print axioms LocalH2.collision_star
#print axioms LocalH2.further_dense
#print axioms LocalH2.radius_cost
#print axioms LocalH2.classify_radius
#print axioms LocalH2.double_excess
#print axioms LocalH2.radius_supply
#print axioms LocalH2.saturated_supply
#print axioms LocalH2.top_third
#print axioms LocalH2.overlap_floor
#print axioms LocalH2.high_overlap
#print axioms LocalH2.high_degree_sum
#print axioms LocalH2.supply_away
#print axioms LocalH2.second_lens
#print axioms LocalH2.branchA_of_failure
#print axioms LocalH2.saturation_hits
#print axioms LocalH2.top_elsewhere
#print axioms LocalH2.bound_with_H1
#print axioms LocalH2.saturated_overlap
#print axioms LocalH2.intersect_floor
#print axioms LocalH2.cross_overlap
#print axioms LocalH2.triple_overlap
#print axioms LocalH2.centres_injective
#print axioms LocalH2.chord_centres
#print axioms LocalH2.four_centres
