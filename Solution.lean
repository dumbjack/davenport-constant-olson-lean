/-
Copyright 2026 Hong Haomiao (洪浩淼). Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace DavenportConstantRankThree

/-- A sequence `s : List G` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G] (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ t.sum = 0

/-- The Davenport constant $\mathsf{D}(G)$ of an additive abelian group $G$: the least natural
number $d$ such that every list over $G$ of length at least $d$ has a nonempty zero-sum sublist. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {d : ℕ | ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s}

/-! ### Indexed sublists and general Davenport constant helpers -/

private def sublistOfFinset {G : Type*} (s : List G) (I : Finset (Fin s.length)) : List G :=
  ((List.finRange s.length).filter (· ∈ I)).map s.get

private lemma sublistOfFinset_sublist {G : Type*} (s : List G) (I : Finset (Fin s.length)) :
    (sublistOfFinset s I).Sublist s := by
  have h1 : ((List.finRange s.length).filter (· ∈ I)).Sublist (List.finRange s.length) :=
    List.filter_sublist
  have h2 := h1.map s.get
  simpa [sublistOfFinset, List.map_get_finRange] using h2

private lemma sublistOfFinset_length {G : Type*} (s : List G) (I : Finset (Fin s.length)) :
    (sublistOfFinset s I).length = I.card := by
  simp only [sublistOfFinset, List.length_map]
  have hnodup : ((List.finRange s.length).filter (· ∈ I)).Nodup :=
    (List.nodup_finRange s.length).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

private lemma list_sum_map_eq_finset_sum {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    (L : List α) (hL : L.Nodup) (f : α → G) :
    (L.map f).sum = ∑ i ∈ L.toFinset, f i := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hL
    have ha : a ∉ rest.toFinset := by simpa using hL.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hL.2]

private lemma sublistOfFinset_sum {G : Type*} [AddCommMonoid G] (s : List G)
    (I : Finset (Fin s.length)) :
    (sublistOfFinset s I).sum = ∑ i ∈ I, s.get i := by
  simp only [sublistOfFinset]
  have hnodup : ((List.finRange s.length).filter (· ∈ I)).Nodup :=
    (List.nodup_finRange s.length).filter _
  have hset : ((List.finRange s.length).filter (· ∈ I)).toFinset = I := by
    ext i; simp
  rw [list_sum_map_eq_finset_sum _ hnodup s.get, hset]

private lemma hasNonemptyZeroSumSublist_of_finset {G : Type*} [AddCommGroup G]
    (s : List G) (I : Finset (Fin s.length)) (hI : I.Nonempty) (hsum : ∑ i ∈ I, s.get i = 0) :
    HasNonemptyZeroSumSublist s := by
  refine ⟨sublistOfFinset s I, sublistOfFinset_sublist s I, ?_, ?_⟩
  · intro hnil
    have hcard : I.card = 0 := by rw [← sublistOfFinset_length s I, hnil]; rfl
    exact hI.ne_empty (Finset.card_eq_zero.mp hcard)
  · rw [sublistOfFinset_sum, hsum]

private lemma davenportConstant_eq_of_bounds {G : Type*} [AddCommGroup G] {d : ℕ}
    (hub : ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s)
    (hlb : ∃ s : List G, s.length = d - 1 ∧ ¬ HasNonemptyZeroSumSublist s)
    (hd : 1 ≤ d) :
    davenportConstant G = d := by
  rw [davenportConstant]
  refine le_antisymm (Nat.sInf_le hub) (le_csInf ⟨d, hub⟩ fun k hk ↦ ?_)
  by_contra hlt
  have hle : k ≤ d - 1 := by omega
  obtain ⟨s, hslen, hsno⟩ := hlb
  exact hsno (hk s (by omega))

/-! ### Part 1: Olson's theorem for rank-three $p$-groups via $\mathbb{F}_p[G]$ nilpotency -/

private lemma mul_prod_linear_comb_eq_zero {R : Type*} [CommRing R] {x₁ x₂ x₃ : R}
    {A B C : ℕ} (h₁ : x₁ ^ A = 0) (h₂ : x₂ ^ B = 0) (h₃ : x₃ ^ C = 0) :
    ∀ (L : List (R × R × R)) (i j k : ℕ),
      A + B + C ≤ i + j + k + L.length + 2 →
      x₁ ^ i * x₂ ^ j * x₃ ^ k *
        (L.map fun t ↦ t.1 * x₁ + t.2.1 * x₂ + t.2.2 * x₃).prod = 0 := by
  intro L
  induction L with
  | nil =>
    intro i j k h
    simp only [List.length_nil, List.map_nil, List.prod_nil, mul_one] at h ⊢
    have hcase : A ≤ i ∨ B ≤ j ∨ C ≤ k := by omega
    rcases hcase with hi | hj | hk
    · have : x₁ ^ i = 0 := by
        rw [← Nat.add_sub_of_le hi, pow_add, h₁, zero_mul]
      simp [this]
    · have : x₂ ^ j = 0 := by
        rw [← Nat.add_sub_of_le hj, pow_add, h₂, zero_mul]
      simp [this]
    · have : x₃ ^ k = 0 := by
        rw [← Nat.add_sub_of_le hk, pow_add, h₃, zero_mul]
      simp [this]
  | cons t rest ih =>
    intro i j k h
    simp only [List.length_cons, List.map_cons, List.prod_cons] at h ⊢
    set P := (rest.map fun t ↦ t.1 * x₁ + t.2.1 * x₂ + t.2.2 * x₃).prod
    have hsplit :
        x₁ ^ i * x₂ ^ j * x₃ ^ k * ((t.1 * x₁ + t.2.1 * x₂ + t.2.2 * x₃) * P) =
          t.1 * (x₁ ^ (i + 1) * x₂ ^ j * x₃ ^ k * P) +
          t.2.1 * (x₁ ^ i * x₂ ^ (j + 1) * x₃ ^ k * P) +
          t.2.2 * (x₁ ^ i * x₂ ^ j * x₃ ^ (k + 1) * P) := by
      simp only [pow_succ]
      ring
    rw [hsplit, ih (i + 1) j k (by omega), ih i (j + 1) k (by omega), ih i j (k + 1) (by omega)]
    ring

private lemma one_sub_single_nsmul {k G : Type*} [CommRing k] [AddCommGroup G]
    (e : G) (n : ℕ) :
    ∃ r : AddMonoidAlgebra k G,
      (1 : AddMonoidAlgebra k G) - AddMonoidAlgebra.single (n • e) 1 =
        r * (1 - AddMonoidAlgebra.single e 1) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + AddMonoidAlgebra.single (n • e) 1, ?_⟩
    have hmul : AddMonoidAlgebra.single (n • e) (1 : k) * AddMonoidAlgebra.single e 1 =
        AddMonoidAlgebra.single ((n + 1) • e) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul, add_nsmul, one_nsmul]
    calc
      (1 : AddMonoidAlgebra k G) - AddMonoidAlgebra.single ((n + 1) • e) 1
          = (1 - AddMonoidAlgebra.single (n • e) 1) +
            AddMonoidAlgebra.single (n • e) 1 * (1 - AddMonoidAlgebra.single e 1) := by
              rw [mul_sub, mul_one, hmul]; ring
      _ = r * (1 - AddMonoidAlgebra.single e 1) +
            AddMonoidAlgebra.single (n • e) 1 * (1 - AddMonoidAlgebra.single e 1) := by
              rw [hr]
      _ = (r + AddMonoidAlgebra.single (n • e) 1) * (1 - AddMonoidAlgebra.single e 1) := by
              ring

private lemma prod_one_sub_single {k G : Type*} [CommRing k] [AddCommGroup G]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → G) :
    ∏ i ∈ S, ((1 : AddMonoidAlgebra k G) - AddMonoidAlgebra.single (f i) 1) =
      ∑ I ∈ S.powerset,
        ((-1 : k) ^ I.card) • AddMonoidAlgebra.single (∑ i ∈ I, f i) (1 : k) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [AddMonoidAlgebra.one_def]
  | insert a S ha ih =>
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT₂
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a U))
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
      Finset.sum_union hdisj,
      Finset.sum_image (fun I hI J hJ h ↦ by
        have haI : a ∉ I := fun hmem ↦ ha (Finset.mem_powerset.mp hI hmem)
        have haJ : a ∉ J := fun hmem ↦ ha (Finset.mem_powerset.mp hJ hmem)
        have := congrArg (fun T ↦ T.erase a) h
        simpa [Finset.erase_insert haI, Finset.erase_insert haJ] using this)]
    rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have haI : a ∉ I := fun hmem ↦ ha (Finset.mem_powerset.mp hI hmem)
    rw [Finset.card_insert_of_notMem haI, Finset.sum_insert haI, pow_succ',
      neg_one_mul, neg_smul, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul]

private lemma olson_rank_three_upper (p a b c : ℕ) (hp : p.Prime)
    (s : List (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)))
    (hs : p ^ a + p ^ b + p ^ c - 2 ≤ s.length) :
    HasNonemptyZeroSumSublist s := by
  have : Fact p.Prime := ⟨hp⟩
  let G := ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)
  let R := AddMonoidAlgebra (ZMod p) G
  have hcharR : CharP R p := by
    refine ⟨fun n ↦ ?_⟩
    have hn : (n : R) = AddMonoidAlgebra.single (0 : G) (n : ZMod p) := by
      rw [← map_natCast (AddMonoidAlgebra.singleZeroRingHom (R := ZMod p) (M := G))]
      rfl
    rw [hn]
    constructor
    · intro h
      have h0 : (n : ZMod p) = 0 := by
        have := congrArg (fun f : AddMonoidAlgebra (ZMod p) G ↦ f.coeff 0) h
        simpa [AddMonoidAlgebra.coeff_single] using this
      exact (ZMod.natCast_eq_zero_iff n p).mp h0
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff n p).mpr hdvd, AddMonoidAlgebra.single_zero]
  let e₁ : G := (1, 0, 0)
  let e₂ : G := (0, 1, 0)
  let e₃ : G := (0, 0, 1)
  let x₁ : R := 1 - AddMonoidAlgebra.single e₁ 1
  let x₂ : R := 1 - AddMonoidAlgebra.single e₂ 1
  let x₃ : R := 1 - AddMonoidAlgebra.single e₃ 1
  have hx_pow : ∀ (e : G) (n : ℕ), p ^ n • e = 0 →
      ((1 : R) - AddMonoidAlgebra.single e 1) ^ (p ^ n) = 0 := by
    intro e n he
    rw [sub_pow_char_pow (1 : R) (AddMonoidAlgebra.single e 1) n, one_pow,
      AddMonoidAlgebra.single_pow, one_pow, he, ← AddMonoidAlgebra.one_def, sub_self]
  have hx₁ : x₁ ^ (p ^ a) = 0 := hx_pow e₁ a (by
    change p ^ a • ((1, 0, 0) : ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) = 0
    ext <;> simp)
  have hx₂ : x₂ ^ (p ^ b) = 0 := hx_pow e₂ b (by
    change p ^ b • ((0, 1, 0) : ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) = 0
    ext <;> simp)
  have hx₃ : x₃ ^ (p ^ c) = 0 := hx_pow e₃ c (by
    change p ^ c • ((0, 0, 1) : ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) = 0
    ext <;> simp)
  have hdecomp : ∀ g : G, ∃ t : R × R × R,
      (1 : R) - AddMonoidAlgebra.single g 1 = t.1 * x₁ + t.2.1 * x₂ + t.2.2 * x₃ := by
    rintro ⟨u, v, w⟩
    have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
    have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
    have hgu : ((u, v, w) : G) = u.val • e₁ + v.val • e₂ + w.val • e₃ := by
      change (u, v, w) =
        u.val • ((1, 0, 0) : ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) +
        v.val • ((0, 1, 0) : ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) +
        w.val • ((0, 0, 1) : ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c))
      ext <;> simp
    obtain ⟨r₁, hr₁⟩ := one_sub_single_nsmul (k := ZMod p) e₁ u.val
    obtain ⟨r₂, hr₂⟩ := one_sub_single_nsmul (k := ZMod p) e₂ v.val
    obtain ⟨r₃, hr₃⟩ := one_sub_single_nsmul (k := ZMod p) e₃ w.val
    refine ⟨(r₁, AddMonoidAlgebra.single (u.val • e₁) 1 * r₂,
      AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂) 1 * r₃), ?_⟩
    rw [hgu]
    have hm12 : AddMonoidAlgebra.single (u.val • e₁) (1 : ZMod p) *
        AddMonoidAlgebra.single (v.val • e₂) 1 =
        AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have hm123 : AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂) (1 : ZMod p) *
        AddMonoidAlgebra.single (w.val • e₃) 1 =
        AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂ + w.val • e₃) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have hid : (1 : R) - AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂ + w.val • e₃) 1 =
        (1 - AddMonoidAlgebra.single (u.val • e₁) 1) +
        AddMonoidAlgebra.single (u.val • e₁) 1 * (1 - AddMonoidAlgebra.single (v.val • e₂) 1) +
        AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂) 1 *
          (1 - AddMonoidAlgebra.single (w.val • e₃) 1) := by
      rw [mul_sub, mul_one, mul_sub, mul_one, hm12, hm123]
      ring
    rw [hid, hr₁, hr₂, hr₃]
    change r₁ * x₁ + AddMonoidAlgebra.single (u.val • e₁) 1 * (r₂ * x₂) +
      AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂) 1 * (r₃ * x₃) =
      r₁ * x₁ + (AddMonoidAlgebra.single (u.val • e₁) 1 * r₂) * x₂ +
      (AddMonoidAlgebra.single (u.val • e₁ + v.val • e₂) 1 * r₃) * x₃
    ring
  choose coeff hcoeff using hdecomp
  have hprod_zero :
      ∏ i : Fin s.length, ((1 : R) - AddMonoidAlgebra.single (s.get i) 1) = 0 := by
    let L : List (R × R × R) := s.map coeff
    have hLlen : L.length = s.length := List.length_map _
    have hlist_eq : (L.map fun t ↦ t.1 * x₁ + t.2.1 * x₂ + t.2.2 * x₃).prod =
        ∏ i : Fin s.length, ((1 : R) - AddMonoidAlgebra.single (s.get i) 1) := by
      rw [List.map_map]
      have hmap : (s.map ((fun t : R × R × R ↦ t.1 * x₁ + t.2.1 * x₂ + t.2.2 * x₃) ∘ coeff)) =
          (List.finRange s.length).map
            (fun i ↦ (1 : R) - AddMonoidAlgebra.single (s.get i) 1) := by
        conv_lhs => rw [← List.map_get_finRange s]
        rw [List.map_map]
        refine List.map_congr_left fun i _ ↦ ?_
        exact (hcoeff (s.get i)).symm
      rw [hmap, ← Fin.prod_univ_def]
    rw [← hlist_eq]
    have h0 := mul_prod_linear_comb_eq_zero hx₁ hx₂ hx₃ L 0 0 0 (by omega)
    simpa using h0
  by_contra hno
  have hnonzero : ∀ I : Finset (Fin s.length), I.Nonempty → ∑ i ∈ I, s.get i ≠ 0 :=
    fun I hI hsum ↦ hno (hasNonemptyZeroSumSublist_of_finset s I hI hsum)
  have heval : (∏ i : Fin s.length,
      ((1 : AddMonoidAlgebra (ZMod p) G) - AddMonoidAlgebra.single (s.get i) 1)).coeff 0 = 1 := by
    rw [prod_one_sub_single]
    change (AddMonoidAlgebra.coeffAddEquiv
      (∑ I ∈ (Finset.univ : Finset (Fin s.length)).powerset,
        ((-1 : ZMod p) ^ I.card) • AddMonoidAlgebra.single (∑ i ∈ I, s.get i) (1 : ZMod p))) 0 = 1
    rw [map_sum]
    have hsum_eval : ∀ (T : Finset (Finset (Fin s.length)))
        (F : Finset (Fin s.length) → (G →₀ ZMod p)),
        (∑ I ∈ T, F I) 0 = ∑ I ∈ T, F I 0 := by
      intro T F
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_eval]
    rw [Finset.sum_eq_single (∅ : Finset (Fin s.length))]
    · simp [AddMonoidAlgebra.coeffAddEquiv, AddMonoidAlgebra.coeff_single]
    · intro I _ hIne
      have hsum : ∑ i ∈ I, s.get i ≠ 0 := hnonzero I (Finset.nonempty_iff_ne_empty.mpr hIne)
      simp [AddMonoidAlgebra.coeffAddEquiv, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (by simpa [List.get_eq_getElem] using hsum.symm)
    · intro hmem
      exact (hmem (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim
  have hprod_zero' : (∏ i : Fin s.length,
      ((1 : AddMonoidAlgebra (ZMod p) G) - AddMonoidAlgebra.single (s.get i) 1)) = 0 := hprod_zero
  rw [hprod_zero'] at heval
  simp at heval

private lemma replicate_sublist_iff {α : Type*} {a : α} {n : ℕ} {t : List α} :
    t.Sublist (List.replicate n a) ↔ ∃ k ≤ n, t = List.replicate k a := by
  constructor
  · intro h
    refine ⟨t.length, h.length_le.trans_eq (List.length_replicate), ?_⟩
    rw [List.eq_replicate_iff]
    exact ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (h.subset hx)⟩
  · rintro ⟨k, hk, rfl⟩
    exact List.replicate_sublist_replicate a |>.mpr hk

private lemma olson_rank_three_lower (p a b c : ℕ) (hp : p.Prime) :
    ∃ s : List (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)),
      s.length = p ^ a + p ^ b + p ^ c - 3 ∧ ¬ HasNonemptyZeroSumSublist s := by
  let G := ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)
  let s₁ : List G := List.replicate (p ^ a - 1) (1, 0, 0)
  let s₂ : List G := List.replicate (p ^ b - 1) (0, 1, 0)
  let s₃ : List G := List.replicate (p ^ c - 1) (0, 0, 1)
  have ha1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have hb1 : 1 ≤ p ^ b := Nat.one_le_pow b p hp.pos
  have hc1 : 1 ≤ p ^ c := Nat.one_le_pow c p hp.pos
  refine ⟨s₁ ++ s₂ ++ s₃, ?_, ?_⟩
  · simp only [s₁, s₂, s₃, List.length_append, List.length_replicate]
    omega
  · rintro ⟨t, hsub, hne, hsum⟩
    rw [List.sublist_append_iff] at hsub
    obtain ⟨t₁₂, t₃, rfl, hsub₁₂, hsub₃⟩ := hsub
    rw [List.sublist_append_iff] at hsub₁₂
    obtain ⟨t₁, t₂, rfl, hsub₁, hsub₂⟩ := hsub₁₂
    obtain ⟨k₁, hk₁, rfl⟩ := replicate_sublist_iff.mp hsub₁
    obtain ⟨k₂, hk₂, rfl⟩ := replicate_sublist_iff.mp hsub₂
    obtain ⟨k₃, hk₃, rfl⟩ := replicate_sublist_iff.mp hsub₃
    have hsum' : ((k₁ : ZMod (p ^ a)), (k₂ : ZMod (p ^ b)), (k₃ : ZMod (p ^ c))) = (0, 0, 0) := by
      simpa [List.sum_append, List.sum_replicate, nsmul_eq_mul] using hsum
    have h1 : (k₁ : ZMod (p ^ a)) = 0 := congrArg Prod.fst hsum'
    have h2 : (k₂ : ZMod (p ^ b)) = 0 := congrArg (fun x ↦ x.2.1) hsum'
    have h3 : (k₃ : ZMod (p ^ c)) = 0 := congrArg (fun x ↦ x.2.2) hsum'
    have hk₁0 : k₁ = 0 := by
      have hdvd : p ^ a ∣ k₁ := (ZMod.natCast_eq_zero_iff k₁ (p ^ a)).mp h1
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    have hk₂0 : k₂ = 0 := by
      have hdvd : p ^ b ∣ k₂ := (ZMod.natCast_eq_zero_iff k₂ (p ^ b)).mp h2
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    have hk₃0 : k₃ = 0 := by
      have hdvd : p ^ c ∣ k₃ := (ZMod.natCast_eq_zero_iff k₃ (p ^ c)).mp h3
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    subst hk₁0; subst hk₂0; subst hk₃0
    exact hne rfl

/--
**Olson's theorem for rank-three $p$-groups** (Olson 1969).

For every prime $p$ and exponents $a \le b \le c$,
$$
  \mathsf{D}(\mathbb{Z}/p^a\mathbb{Z} \times \mathbb{Z}/p^b\mathbb{Z} \times \mathbb{Z}/p^c\mathbb{Z})
    = p^a + p^b + p^c - 2.
$$
-/
theorem davenport_constant_rank_three.variants.prime_power (p a b c : ℕ)
    (hp : p.Prime) (hab : a ≤ b) (hbc : b ≤ c) :
    davenportConstant (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) =
      p ^ a + p ^ b + p ^ c - 2 := by
  have _ := hab
  have _ := hbc
  have ha1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have hb1 : 1 ≤ p ^ b := Nat.one_le_pow b p hp.pos
  have hc1 : 1 ≤ p ^ c := Nat.one_le_pow c p hp.pos
  refine davenportConstant_eq_of_bounds (olson_rank_three_upper p a b c hp) ?_ (by omega)
  obtain ⟨s, hslen, hsno⟩ := olson_rank_three_lower p a b c hp
  exact ⟨s, by omega, hsno⟩

/-! ### Part 2: Short zero-sum constant $\eta(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) \le 3p - 2$ -/

private lemma exists_zero_sum_zmod_prime_sq {p : ℕ} (hp : p.Prime)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ZMod p × ZMod p)
    (hS : 2 * p - 1 ≤ S.card) :
    ∃ I ⊆ S, I.Nonempty ∧ ∑ i ∈ I, f i = 0 := by
  let L : List ι := S.toList
  have hLnodup : L.Nodup := Finset.nodup_toList S
  have hLlen : L.length = S.card := Finset.length_toList S
  let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
  let lift : ZMod p × ZMod p →+ ZMod (p ^ 0) × ZMod (p ^ 1) × ZMod (p ^ 1) :=
    AddMonoidHom.prod (0 : ZMod p × ZMod p →+ ZMod (p ^ 0))
      (AddMonoidHom.prodMap e.toAddMonoidHom e.toAddMonoidHom)
  let s := L.map (fun i ↦ lift (f i))
  have hs_len : p ^ 0 + p ^ 1 + p ^ 1 - 2 ≤ s.length := by
    simp only [s, List.length_map, hLlen, pow_zero, pow_one]
    omega
  obtain ⟨t, hsub, hne, hsum⟩ := olson_rank_three_upper p 0 1 1 hp s hs_len
  obtain ⟨L', hL'sub, rfl⟩ := List.sublist_map_iff.mp hsub
  have hL'nodup : L'.Nodup := hL'sub.nodup hLnodup
  refine ⟨L'.toFinset, ?_, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_toList.mp (hL'sub.subset (List.mem_toFinset.mp hi))
  · rw [List.toFinset_nonempty_iff]
    intro hnil
    exact hne (by simp [hnil])
  · rw [← list_sum_map_eq_finset_sum L' hL'nodup f]
    have hlift_sum : lift (L'.map f).sum = 0 := by
      rw [map_list_sum, List.map_map]
      exact hsum
    have h1 : e (L'.map f).sum.1 = 0 := congrArg (fun x ↦ x.2.1) hlift_sum
    have h2 : e (L'.map f).sum.2 = 0 := congrArg (fun x ↦ x.2.2) hlift_sum
    exact Prod.ext (e.map_eq_zero_iff.mp h1) (e.map_eq_zero_iff.mp h2)

private lemma exists_short_zero_sum_zmod_prime_sq {p : ℕ} (hp : p.Prime)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ZMod p × ZMod p)
    (hS : 3 * p - 2 ≤ S.card) :
    ∃ I ⊆ S, I.Nonempty ∧ I.card ≤ p ∧ ∑ i ∈ I, f i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hS
  let L : List ι := S₀.toList
  have hLnodup : L.Nodup := Finset.nodup_toList S₀
  have hLlen : L.length = S₀.card := Finset.length_toList S₀
  let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
  let lift : ZMod p × ZMod p → ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1) :=
    fun x ↦ (e x.1, e x.2, 1)
  let s := L.map (lift ∘ f)
  have hs_len : p ^ 1 + p ^ 1 + p ^ 1 - 2 ≤ s.length := by
    simp only [s, List.length_map, hLlen, hS₀card, pow_one]
    omega
  obtain ⟨t, hsub, hne, hsum⟩ := olson_rank_three_upper p 1 1 1 hp s hs_len
  obtain ⟨L', hL'sub, rfl⟩ := List.sublist_map_iff.mp hsub
  have hL'nodup : L'.Nodup := hL'sub.nodup hLnodup
  set I : Finset ι := L'.toFinset
  have hIS₀ : I ⊆ S₀ := fun i hi ↦ Finset.mem_toList.mp (hL'sub.subset (List.mem_toFinset.mp hi))
  have hIS : I ⊆ S := hIS₀.trans hS₀sub
  have hIne : I.Nonempty := by
    rw [List.toFinset_nonempty_iff]
    intro hnil
    exact hne (by simp [hnil])
  have hIcard : I.card = L'.length := List.toFinset_card_of_nodup hL'nodup
  have hIcard_le : I.card ≤ 3 * p - 2 := (Finset.card_le_card hIS₀).trans_eq hS₀card
  have hIsum : ∑ i ∈ I, f i = 0 := by
    rw [← list_sum_map_eq_finset_sum L' hL'nodup f]
    let proj12 : ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1) →+ ZMod p × ZMod p :=
      AddMonoidHom.prod
        (e.symm.toAddMonoidHom.comp (AddMonoidHom.fst _ _))
        (e.symm.toAddMonoidHom.comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)))
    have hproj := congrArg proj12 hsum
    rw [map_list_sum, List.map_map, map_zero] at hproj
    have hcomp : proj12 ∘ lift ∘ f = f := by
      funext i
      simp [proj12, lift]
    rwa [hcomp] at hproj
  have hdvd : p ∣ I.card := by
    let proj3 : ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1) →+ ZMod (p ^ 1) :=
      (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
    have h3 : (L'.map fun _ ↦ (1 : ZMod (p ^ 1))).sum = 0 := by
      have hproj := congrArg proj3 hsum
      rw [map_list_sum, List.map_map, map_zero] at hproj
      exact hproj
    have h3' : (I.card : ZMod (p ^ 1)) = 0 := by
      rw [hIcard]
      simpa [List.map_const', List.sum_replicate, nsmul_eq_mul] using h3
    have := (ZMod.natCast_eq_zero_iff I.card (p ^ 1)).mp h3'
    simpa [pow_one] using this
  by_cases hle : I.card ≤ p
  · exact ⟨I, hIS, hIne, hle, hIsum⟩
  · obtain ⟨k, hk⟩ := hdvd
    have hIpos : 0 < I.card := Finset.card_pos.mpr hIne
    have hpk_lt : p * k < 3 * p := by omega
    have hpk_gt : p < p * k := by omega
    have hk_lt : k < 3 := by nlinarith
    have hk_gt : 1 < k := by nlinarith
    have hk2 : k = 2 := by omega
    have hI2p : I.card = 2 * p := by rw [hk, hk2]; ring
    obtain ⟨x, hxI⟩ := hIne
    have herase_card : 2 * p - 1 ≤ (I.erase x).card := by
      rw [Finset.card_erase_of_mem hxI, hI2p]
    obtain ⟨J, hJsub, hJne, hJsum⟩ := exists_zero_sum_zmod_prime_sq hp (I.erase x) f herase_card
    have hJI : J ⊆ I := hJsub.trans (Finset.erase_subset x I)
    have hxnotJ : x ∉ J := fun hxJ ↦ (Finset.mem_erase.mp (hJsub hxJ)).1 rfl
    set K : Finset ι := I \ J
    have hKne : K.Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxnotJ⟩⟩
    have hKI : K ⊆ I := Finset.sdiff_subset
    have hKsum : ∑ i ∈ K, f i = 0 := by
      have hadd := Finset.sum_sdiff hJI (f := f)
      rw [hJsum, hIsum, add_zero] at hadd
      exact hadd
    have hcard_add : K.card + J.card = 2 * p := by
      rw [Finset.card_sdiff_add_card_eq_card hJI, hI2p]
    by_cases hJle : J.card ≤ p
    · exact ⟨J, hJI.trans hIS, hJne, hJle, hJsum⟩
    · exact ⟨K, hKI.trans hIS, hKne, by omega, hKsum⟩

/-! ### Part 3: Olson's Theorem for Rank-Two Groups -/

private lemma exists_finset_of_hasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G]
    (s : List G) (h : HasNonemptyZeroSumSublist s) :
    ∃ I : Finset (Fin s.length), I.Nonempty ∧ ∑ i ∈ I, s.get i = 0 := by
  obtain ⟨t, hsub, hne, hsum⟩ := h
  have hs_eq : s = (List.finRange s.length).map s.get := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [hs_eq] at hsub
  obtain ⟨L', hL'sub, rfl⟩ := List.sublist_map_iff.mp hsub
  have hL'nodup : L'.Nodup := hL'sub.nodup (List.nodup_finRange s.length)
  refine ⟨L'.toFinset, ?_, ?_⟩
  · rw [List.toFinset_nonempty_iff]
    intro hnil
    exact hne (by simp [hnil])
  · rw [← list_sum_map_eq_finset_sum L' hL'nodup s.get]
    exact hsum

private lemma davenport_rank_one_upper (n₂ : ℕ) (hn₂ : 1 ≤ n₂)
    (s : List (ZMod 1 × ZMod n₂)) (hs : n₂ ≤ s.length) :
    HasNonemptyZeroSumSublist s := by
  have : NeZero n₂ := ⟨by omega⟩
  let P : Fin (n₂ + 1) → ZMod 1 × ZMod n₂ := fun k ↦ (s.take k.1).sum
  have hcard : Fintype.card (ZMod 1 × ZMod n₂) < Fintype.card (Fin (n₂ + 1)) := by
    simp [ZMod.card]
  obtain ⟨i, j, hij, hPij⟩ := Fintype.exists_ne_map_eq_of_card_lt P hcard
  have haux : ∀ a b : Fin (n₂ + 1), a.1 < b.1 → P a = P b → HasNonemptyZeroSumSublist s := by
    intro a b hab hPab
    let t := (s.drop a.1).take (b.1 - a.1)
    have hsplit : s.take b.1 = s.take a.1 ++ t := by
      have hb : b.1 = a.1 + (b.1 - a.1) := by omega
      conv_lhs => rw [hb, List.take_add]
    refine ⟨t, (List.take_sublist _ _).trans (List.drop_sublist _ _), ?_, ?_⟩
    · intro hnil
      have hlen : t.length = 0 := by simp [hnil]
      simp only [t, List.length_take, List.length_drop] at hlen
      omega
    · have hsum_eq : (s.take b.1).sum = (s.take a.1).sum + t.sum := by
        rw [hsplit, List.sum_append]
      have hP : (s.take a.1).sum = (s.take b.1).sum := hPab
      rw [hsum_eq] at hP
      exact add_left_cancel (a := (s.take a.1).sum) (by simpa using hP.symm)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact haux i j hlt hPij
  · exact haux j i hgt hPij.symm

private def zmodMulHom (p m : ℕ) : ZMod m →+ ZMod (p * m) :=
  ZMod.lift m ⟨zmultiplesHom (ZMod (p * m)) (p : ZMod (p * m)), by
    simp only [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    rw [← Nat.cast_mul, mul_comm, ZMod.natCast_self]⟩

private lemma zmodMulHom_natCast (p m k : ℕ) :
    zmodMulHom p m (k : ZMod m) = ((k * p : ℕ) : ZMod (p * m)) := by
  unfold zmodMulHom
  have h1 : (k : ZMod m) = ((k : ℤ) : ZMod m) := by simp
  rw [h1, ZMod.lift_coe]
  simp

private lemma exists_zmodMulHom_of_castHom_eq_zero {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (x : ZMod (p * m)) (hx : ZMod.castHom (dvd_mul_right p m) (ZMod p) x = 0) :
    ∃ u : ZMod m, zmodMulHom p m u = x := by
  have : NeZero (p * m) := ⟨by positivity⟩
  have hcast : ((x.val : ℕ) : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_mul_right p m) (ZMod p) ((x.val : ℕ) : ZMod (p * m)) = 0 := by
      rwa [ZMod.natCast_zmod_val]
    simpa [map_natCast] using h1
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨(q : ZMod m), ?_⟩
  rw [zmodMulHom_natCast, mul_comm q p, ← hq, ZMod.natCast_zmod_val]

private def rankTwoLift (p m₁ m₂ : ℕ) :
    ZMod m₁ × ZMod m₂ →+ ZMod (p * m₁) × ZMod (p * m₂) :=
  AddMonoidHom.prodMap (zmodMulHom p m₁) (zmodMulHom p m₂)

private def rankTwoProj (p m₁ m₂ : ℕ) :
    ZMod (p * m₁) × ZMod (p * m₂) →+ ZMod p × ZMod p :=
  AddMonoidHom.prodMap
    (ZMod.castHom (dvd_mul_right p m₁) (ZMod p))
    (ZMod.castHom (dvd_mul_right p m₂) (ZMod p))

private lemma exists_rankTwoLift_of_proj_eq_zero {p m₁ m₂ : ℕ}
    (hp : 0 < p) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (x : ZMod (p * m₁) × ZMod (p * m₂)) (hx : rankTwoProj p m₁ m₂ x = 0) :
    ∃ u : ZMod m₁ × ZMod m₂, rankTwoLift p m₁ m₂ u = x := by
  have h1 : ZMod.castHom (dvd_mul_right p m₁) (ZMod p) x.1 = 0 := congrArg Prod.fst hx
  have h2 : ZMod.castHom (dvd_mul_right p m₂) (ZMod p) x.2 = 0 := congrArg Prod.snd hx
  obtain ⟨u₁, hu₁⟩ := exists_zmodMulHom_of_castHom_eq_zero hp hm₁ x.1 h1
  obtain ⟨u₂, hu₂⟩ := exists_zmodMulHom_of_castHom_eq_zero hp hm₂ x.2 h2
  exact ⟨(u₁, u₂), Prod.ext hu₁ hu₂⟩

private lemma extract_disjoint_zero_sums {p : ℕ} (hp : p.Prime)
    {ι : Type*} [DecidableEq ι] (r : ℕ) (S : Finset ι) (f : ι → ZMod p × ZMod p)
    (hS : p * r + (2 * p - 1) ≤ S.card) :
    ∃ B : Fin (r + 1) → Finset ι,
      (∀ j, B j ⊆ S) ∧ (∀ j, (B j).Nonempty) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
      (∀ j, ∑ i ∈ B j, f i = 0) := by
  induction r generalizing S with
  | zero =>
    obtain ⟨I, hIS, hIne, hIsum⟩ := exists_zero_sum_zmod_prime_sq hp S f (by omega)
    refine ⟨fun _ ↦ I, fun _ ↦ hIS, fun _ ↦ hIne, ?_, fun _ ↦ hIsum⟩
    intro j₁ j₂ hne
    exact (hne (Fin.ext (by omega))).elim
  | succ r ih =>
    have hp2 : 2 ≤ p := hp.two_le
    have hpr : p ≤ p * (r + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos r)
    have hS3 : 3 * p - 2 ≤ S.card := by omega
    obtain ⟨I, hIS, hIne, hIcard, hIsum⟩ := exists_short_zero_sum_zmod_prime_sq hp S f hS3
    have hS'card : p * r + (2 * p - 1) ≤ (S \ I).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIS]
      have : p * (r + 1) = p * r + p := by ring
      omega
    obtain ⟨B', hB'sub, hB'ne, hB'disj, hB'sum⟩ := ih (S \ I) hS'card
    refine ⟨Fin.cons I B', ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases hIS (fun k ↦ (hB'sub k).trans Finset.sdiff_subset) j
    · intro j
      refine Fin.cases hIne hB'ne j
    · intro j₁
      refine Fin.cases ?_ (fun k₁ ↦ ?_) j₁
      · intro j₂
        refine Fin.cases (fun h ↦ (h rfl).elim) (fun k₂ _ ↦ ?_) j₂
        exact Finset.disjoint_of_subset_right (hB'sub k₂) disjoint_sdiff_self_right
      · intro j₂
        refine Fin.cases (fun _ ↦ ?_) (fun k₂ h ↦ ?_) j₂
        · exact Finset.disjoint_of_subset_left (hB'sub k₁) disjoint_sdiff_self_left
        · exact hB'disj k₁ k₂ (fun hk ↦ h (congrArg Fin.succ hk))
    · intro j
      refine Fin.cases hIsum hB'sum j

private lemma olson_rank_two_upper :
    ∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ → n₁ ∣ n₂ →
      ∀ s : List (ZMod n₁ × ZMod n₂), n₁ + n₂ - 1 ≤ s.length →
        HasNonemptyZeroSumSublist s := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | ind n₁ ih =>
    intro n₂ hn₁ hn₂ h12 s hs
    by_cases h1 : n₁ = 1
    · subst h1
      exact davenport_rank_one_upper n₂ hn₂ s (by omega)
    · obtain ⟨p, hp, hpn₁⟩ := Nat.exists_prime_and_dvd h1
      have hpn₂ : p ∣ n₂ := dvd_trans hpn₁ h12
      obtain ⟨m₁, hm₁_eq⟩ := hpn₁
      obtain ⟨m₂, hm₂_eq⟩ := hpn₂
      have hp2 : 2 ≤ p := hp.two_le
      have hm₁_pos : 1 ≤ m₁ := by nlinarith
      have hm₂_pos : 1 ≤ m₂ := by nlinarith
      have hm₁_lt : m₁ < n₁ := by nlinarith
      have hm₁₂ : m₁ ∣ m₂ := by
        obtain ⟨k, hk⟩ := h12
        refine ⟨k, ?_⟩
        have : p * m₂ = p * (m₁ * k) := by rw [← hm₂_eq, hk, hm₁_eq, mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      subst hm₁_eq; subst hm₂_eq
      set r := m₁ + m₂ - 2
      have hcard : p * r + (2 * p - 1) ≤ (Finset.univ : Finset (Fin s.length)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have hr_eq : p * r + (2 * p - 1) = p * m₁ + p * m₂ - 1 := by
          dsimp only [r]
          zify [show 2 ≤ m₁ + m₂ by omega, show 1 ≤ 2 * p by omega, show 1 ≤ p * m₁ + p * m₂ by nlinarith]
          ring
        rw [hr_eq]
        exact hs
      obtain ⟨B, _, hBne, hBdisj, hBsum⟩ :=
        extract_disjoint_zero_sums hp r Finset.univ (fun i ↦ rankTwoProj p m₁ m₂ (s.get i)) hcard
      have hlift : ∀ j : Fin (r + 1),
          ∃ u : ZMod m₁ × ZMod m₂, rankTwoLift p m₁ m₂ u = ∑ i ∈ B j, s.get i := by
        intro j
        apply exists_rankTwoLift_of_proj_eq_zero hp.pos hm₁_pos hm₂_pos
        rw [map_sum]
        exact hBsum j
      choose u hu using hlift
      let s' : List (ZMod m₁ × ZMod m₂) := List.ofFn u
      have hs'_len : m₁ + m₂ - 1 ≤ s'.length := by
        simp only [s', List.length_ofFn, r]
        omega
      have hzero' : HasNonemptyZeroSumSublist s' := ih m₁ hm₁_lt m₂ hm₁_pos hm₂_pos hm₁₂ s' hs'_len
      obtain ⟨J, hJne, hJsum⟩ := exists_finset_of_hasNonemptyZeroSumSublist s' hzero'
      let e : Fin s'.length ≃ Fin (r + 1) := finCongr (List.length_ofFn)
      let J' : Finset (Fin (r + 1)) := J.map e.toEmbedding
      have hJ'ne : J'.Nonempty := hJne.map
      have hJ'sum : ∑ j ∈ J', u j = 0 := by
        rw [Finset.sum_map]
        have heq : ∀ i : Fin s'.length, u (e i) = s'.get i := fun i ↦ by
          rw [List.get_eq_getElem]
          simp only [s', e, finCongr_apply, List.getElem_ofFn]
          rfl
        simp_rw [Equiv.coe_toEmbedding, heq]
        exact hJsum
      set I : Finset (Fin s.length) := J'.biUnion B
      have hIne : I.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hJ'ne
        obtain ⟨i₀, hi₀⟩ := hBne j₀
        exact ⟨i₀, Finset.mem_biUnion.mpr ⟨j₀, hj₀, hi₀⟩⟩
      have hIsum : ∑ i ∈ I, s.get i = 0 := by
        rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ hBdisj j₁ j₂ hne)]
        simp_rw [← hu]
        rw [← map_sum, hJ'sum, map_zero]
      exact hasNonemptyZeroSumSublist_of_finset s I hIne hIsum

private lemma olson_rank_two_lower (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ∃ s : List (ZMod n₁ × ZMod n₂),
      s.length = n₁ + n₂ - 2 ∧ ¬ HasNonemptyZeroSumSublist s := by
  let s₁ : List (ZMod n₁ × ZMod n₂) := List.replicate (n₁ - 1) (1, 0)
  let s₂ : List (ZMod n₁ × ZMod n₂) := List.replicate (n₂ - 1) (0, 1)
  refine ⟨s₁ ++ s₂, ?_, ?_⟩
  · simp only [s₁, s₂, List.length_append, List.length_replicate]
    omega
  · rintro ⟨t, hsub, hne, hsum⟩
    rw [List.sublist_append_iff] at hsub
    obtain ⟨t₁, t₂, rfl, hsub₁, hsub₂⟩ := hsub
    obtain ⟨k₁, hk₁, rfl⟩ := replicate_sublist_iff.mp hsub₁
    obtain ⟨k₂, hk₂, rfl⟩ := replicate_sublist_iff.mp hsub₂
    have hsum' : ((k₁ : ZMod n₁), (k₂ : ZMod n₂)) = (0, 0) := by
      simpa [List.sum_append, List.sum_replicate, nsmul_eq_mul] using hsum
    have h1 : (k₁ : ZMod n₁) = 0 := congrArg Prod.fst hsum'
    have h2 : (k₂ : ZMod n₂) = 0 := congrArg Prod.snd hsum'
    have hk₁0 : k₁ = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff k₁ n₁).mp h1) (by omega)
    have hk₂0 : k₂ = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff k₂ n₂).mp h2) (by omega)
    subst hk₁0; subst hk₂0
    exact hne rfl

/--
**Olson's theorem for rank-two finite abelian groups** (Olson 1969).

For all positive integers $n_1, n_2 \ge 1$ with $n_1 \mid n_2$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1.
$$
-/
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  refine davenportConstant_eq_of_bounds (olson_rank_two_upper n₁ n₂ hn₁ hn₂ h12) ?_ (by omega)
  obtain ⟨s, hslen, hsno⟩ := olson_rank_two_lower n₁ n₂ hn₁ hn₂
  exact ⟨s, by omega, hsno⟩

end DavenportConstantRankThree
