import Target

open Classical

/-- Prefix reversal of length `L ≤ n` on `Fin n`, definitionally matching `Target.lean`. -/
def pRev (n L : ℕ) (hL : L ≤ n) : Equiv.Perm (Fin n) :=
  let reverseIndex (i : Fin n) : Fin n :=
    if hi : i.val < L then ⟨L - 1 - i.val, by omega⟩ else i
  have reverseIndex_involutive : Function.Involutive reverseIndex := by
    intro i
    by_cases hi : i.val < L
    · have hj : L - 1 - i.val < L := by omega
      apply Fin.ext
      simp only [reverseIndex, dite_eq_left, hi, hj]
      omega
    · simp only [reverseIndex, hi, ↓reduceDIte]
  reverseIndex_involutive.toPerm reverseIndex

lemma pRev_apply_lt {n L : ℕ} (hL : L ≤ n) (i : Fin n) (hi : i.val < L) :
    (pRev n L hL i).val = L - 1 - i.val := by
  simp [pRev, Function.Involutive.toPerm, hi]

lemma pRev_apply_ge {n L : ℕ} (hL : L ≤ n) (i : Fin n) (hi : L ≤ i.val) :
    pRev n L hL i = i := by
  have hnot : ¬ i.val < L := by omega
  simp [pRev, Function.Involutive.toPerm, hnot]

lemma pRev_apply_ge_val {n L : ℕ} (hL : L ≤ n) (i : Fin n) (hi : L ≤ i.val) :
    (pRev n L hL i).val = i.val := by
  rw [pRev_apply_ge hL i hi]

lemma pRev_inv {n L : ℕ} (hL : L ≤ n) : (pRev n L hL)⁻¹ = pRev n L hL := by
  ext i
  by_cases hi : i.val < L
  · have h1 : (pRev n L hL (pRev n L hL i)).val = i.val := by
      have hlt : (pRev n L hL i).val < L := by rw [pRev_apply_lt hL i hi]; omega
      rw [pRev_apply_lt hL _ hlt, pRev_apply_lt hL i hi]; omega
    have h2 : pRev n L hL (pRev n L hL i) = i := Fin.ext h1
    exact congrArg Fin.val ((pRev n L hL).injective (by
      change pRev n L hL ((pRev n L hL).symm i) = pRev n L hL (pRev n L hL i)
      rw [Equiv.apply_symm_apply, h2]))
  · have hge : L ≤ i.val := by omega
    have h2 : pRev n L hL (pRev n L hL i) = i := by
      rw [pRev_apply_ge hL i hge, pRev_apply_ge hL i hge]
    exact congrArg Fin.val ((pRev n L hL).injective (by
      change pRev n L hL ((pRev n L hL).symm i) = pRev n L hL (pRev n L hL i)
      rw [Equiv.apply_symm_apply, h2]))

lemma pRev_mul_self {n L : ℕ} (hL : L ≤ n) : pRev n L hL * pRev n L hL = 1 := by
  conv_lhs => rw [← pRev_inv hL]
  exact inv_mul_cancel _

/-- The three-generator subgroup for `(n, m, k)`. -/
def tripleSubgroup (n m k : ℕ) (hm : m < n) (hkm : k < m) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure {
    pRev n n le_rfl,
    pRev n m (Nat.le_of_lt hm),
    pRev n k (Nat.le_of_lt (lt_trans hkm hm))
  }

/-! Part 1: Upper bound obstructions -/

lemma ne_top_of_invariant_subset {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (P : Fin n → Prop) (hinv : ∀ g ∈ H, ∀ i, P i → P (g i))
    (x y : Fin n) (hx : P x) (hy : ¬ P y) : H ≠ ⊤ := by
  intro htop
  have hswap : Equiv.swap x y ∈ H := htop ▸ Subgroup.mem_top _
  have hPx : P (Equiv.swap x y x) := hinv _ hswap x hx
  rw [Equiv.swap_apply_left] at hPx
  exact hy hPx

lemma ne_top_of_invariant_rel {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (R : Fin n → Fin n → Prop) (hinv : ∀ g ∈ H, ∀ i j, R i j → R (g i) (g j))
    (a b c : Fin n) (hab : R a b) (hac : ¬ R a c) (hab_ne : a ≠ b) (hac_ne : a ≠ c) :
    H ≠ ⊤ := by
  intro htop
  have hswap : Equiv.swap b c ∈ H := htop ▸ Subgroup.mem_top _
  have hR : R (Equiv.swap b c a) (Equiv.swap b c b) := hinv _ hswap a b hab
  rw [Equiv.swap_apply_of_ne_of_ne hab_ne hac_ne, Equiv.swap_apply_left] at hR
  exact hac hR

lemma closure_preserves_pred_iff {n : ℕ} {S : Set (Equiv.Perm (Fin n))}
    (P : Fin n → Prop)
    (hS : ∀ g ∈ S, ∀ i, P i ↔ P (g i)) :
    ∀ g ∈ Subgroup.closure S, ∀ i, P i ↔ P (g i) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => intro i; rfl
  | mul x y _ _ ihx ihy =>
    intro i
    exact (ihy i).trans (ihx (y i))
  | inv x _ ihx =>
    intro i
    have h := ihx (x⁻¹ i)
    have hcancel : x (x⁻¹ i) = i := Equiv.apply_symm_apply x i
    rw [hcancel] at h
    exact h.symm

lemma closure_preserves_rel_iff {n : ℕ} {S : Set (Equiv.Perm (Fin n))}
    (R : Fin n → Fin n → Prop)
    (hS : ∀ g ∈ S, ∀ i j, R i j ↔ R (g i) (g j)) :
    ∀ g ∈ Subgroup.closure S, ∀ i j, R i j ↔ R (g i) (g j) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => intro i j; rfl
  | mul x y _ _ ihx ihy =>
    intro i j
    exact (ihy i j).trans (ihx (y i) (y j))
  | inv x _ ihx =>
    intro i j
    have h := ihx (x⁻¹ i) (x⁻¹ j)
    have hc1 : x (x⁻¹ i) = i := Equiv.apply_symm_apply x i
    have hc2 : x (x⁻¹ j) = j := Equiv.apply_symm_apply x j
    rw [hc1, hc2] at h
    exact h.symm

/-- Odd `k` and odd `m` cannot generate `S_n` for `n ≥ 4`. -/
lemma odd_k_odd_m_ne_top {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (hk_odd : k % 2 = 1) (hm_odd : m % 2 = 1) :
    tripleSubgroup n m k hm hkm ≠ ⊤ := by
  have hn4 : 4 ≤ n := by omega
  have hL_odd : ∀ (L : ℕ) (hL : L ≤ n), L % 2 = 1 →
      ∀ i : Fin n, (pRev n L hL i).val % 2 = i.val % 2 := by
    intro L hL hLo i
    by_cases hi : i.val < L
    · rw [pRev_apply_lt hL i hi]; omega
    · rw [pRev_apply_ge_val hL i (by omega)]
  by_cases hn_odd : n % 2 = 1
  · exact ne_top_of_invariant_subset (fun i : Fin n => i.val % 2 = 0)
      (fun g hg i hi =>
        (closure_preserves_pred_iff (fun i : Fin n => i.val % 2 = 0) (by
          intro x hx a
          rcases hx with rfl | rfl | rfl
          · rw [hL_odd n le_rfl hn_odd a]
          · rw [hL_odd m (Nat.le_of_lt hm) hm_odd a]
          · rw [hL_odd k (Nat.le_of_lt (lt_trans hkm hm)) hk_odd a]) g hg i).mp hi)
      ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
  · have hn_even : n % 2 = 0 := by omega
    exact ne_top_of_invariant_rel (fun i j : Fin n => i.val % 2 = j.val % 2)
      (fun g hg i j hij =>
        (closure_preserves_rel_iff (fun i j : Fin n => i.val % 2 = j.val % 2) (by
          intro x hx a b
          rcases hx with rfl | rfl | rfl
          · rw [pRev_apply_lt le_rfl a a.isLt, pRev_apply_lt le_rfl b b.isLt]; omega
          · rw [hL_odd m (Nat.le_of_lt hm) hm_odd a, hL_odd m (Nat.le_of_lt hm) hm_odd b]
          · rw [hL_odd k (Nat.le_of_lt (lt_trans hkm hm)) hk_odd a,
                hL_odd k (Nat.le_of_lt (lt_trans hkm hm)) hk_odd b]) g hg i j).mp hij)
      ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)

/-- All three `n, m, k` even cannot generate `S_n` for `n ≥ 4`. -/
lemma all_even_ne_top {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (hn_even : n % 2 = 0) (hm_even : m % 2 = 0) (hk_even : k % 2 = 0) :
    tripleSubgroup n m k hm hkm ≠ ⊤ := by
  have hn4 : 4 ≤ n := by omega
  have hL_even : ∀ (L : ℕ) (hL : L ≤ n), L % 2 = 0 →
      ∀ i j : Fin n, i.val / 2 = j.val / 2 ↔ (pRev n L hL i).val / 2 = (pRev n L hL j).val / 2 := by
    intro L hL hLe i j
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [pRev_apply_lt hL i hi, pRev_apply_lt hL j hj]; omega
    · rw [pRev_apply_lt hL i hi, pRev_apply_ge_val hL j (by omega)]; omega
    · rw [pRev_apply_ge_val hL i (by omega), pRev_apply_lt hL j hj]; omega
    · rw [pRev_apply_ge_val hL i (by omega), pRev_apply_ge_val hL j (by omega)]
  exact ne_top_of_invariant_rel (fun i j : Fin n => i.val / 2 = j.val / 2)
    (fun g hg i j hij =>
      (closure_preserves_rel_iff (fun i j : Fin n => i.val / 2 = j.val / 2) (by
        intro x hx a b
        rcases hx with rfl | rfl | rfl
        · exact hL_even n le_rfl hn_even a b
        · exact hL_even m (Nat.le_of_lt hm) hm_even a b
        · exact hL_even k (Nat.le_of_lt (lt_trans hkm hm)) hk_even a b) g hg i j).mp hij)
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
    (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)

/-! Graph component counting on `Fin d` -/

def edgeSetoid {d : ℕ} (E : List (Fin d × Fin d)) : Setoid (Fin d) where
  r := Relation.EqvGen (fun a b => (a, b) ∈ E)
  iseqv := Relation.EqvGen.is_equivalence _

/-- Adding one edge to `E` reduces the number of equivalence classes on `Fin d` by at most 1. -/
lemma card_quotient_cons_le {d : ℕ} (e : Fin d × Fin d) (E : List (Fin d × Fin d)) :
    Fintype.card (Quotient (edgeSetoid E)) ≤ Fintype.card (Quotient (edgeSetoid (e :: E))) + 1 := by
  classical
  let f : Quotient (edgeSetoid E) → Quotient (edgeSetoid (e :: E)) :=
    Quotient.lift (fun x => Quotient.mk (edgeSetoid (e :: E)) x) (by
      intro a b hab
      apply Quotient.sound
      exact Relation.EqvGen.mono (fun x y hxy => List.mem_cons_of_mem e hxy) _ _ hab)
  have hfiber : ∀ x y : Fin d,
      Relation.EqvGen (fun a b => (a, b) ∈ e :: E) x y →
      Relation.EqvGen (fun a b => (a, b) ∈ E) x y ∨
        (Relation.EqvGen (fun a b => (a, b) ∈ E) x e.1 ∧
          Relation.EqvGen (fun a b => (a, b) ∈ E) y e.2) ∨
        (Relation.EqvGen (fun a b => (a, b) ∈ E) x e.2 ∧
          Relation.EqvGen (fun a b => (a, b) ∈ E) y e.1) := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      rcases List.mem_cons.mp hab with h | h
      · have h1 : a = e.1 := congrArg Prod.fst h
        have h2 : b = e.2 := congrArg Prod.snd h
        subst h1; subst h2
        exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
      · exact Or.inl (Relation.EqvGen.rel a b h)
    | refl a => exact Or.inl (Relation.EqvGen.refl a)
    | symm a b _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Relation.EqvGen.symm _ _ h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
      · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a (Relation.EqvGen.symm _ _ h2b))
      · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a (Relation.EqvGen.symm _ _ h2b))
      · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
  let q0 : Quotient (edgeSetoid E) := Quotient.mk (edgeSetoid E) e.2
  have hinj : Function.Injective (fun q : {q : Quotient (edgeSetoid E) // q ≠ q0} => f q.1) := by
    rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
    induction q1 using Quotient.ind with
    | _ x =>
      induction q2 using Quotient.ind with
      | _ y =>
        apply Subtype.ext
        have hxy : Relation.EqvGen (fun a b => (a, b) ∈ e :: E) x y := Quotient.exact heq
        rcases hfiber x y hxy with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Quotient.sound h
        · exact absurd (Quotient.sound h2) hq2
        · exact absurd (Quotient.sound h1) hq1
  have hle : Fintype.card {q : Quotient (edgeSetoid E) // q ≠ q0} ≤
      Fintype.card (Quotient (edgeSetoid (e :: E))) := Fintype.card_le_of_injective _ hinj
  have hsub : Fintype.card {q : Quotient (edgeSetoid E) // q ≠ q0} + 1 =
      Fintype.card (Quotient (edgeSetoid E)) := by
    have h1 : Fintype.card {q : Quotient (edgeSetoid E) // q ≠ q0} =
        ((Finset.univ : Finset (Quotient (edgeSetoid E))).erase q0).card := by
      rw [Fintype.card_subtype]
      congr 1; ext q; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ q0), Finset.card_univ]
    have hpos : 0 < Fintype.card (Quotient (edgeSetoid E)) := Fintype.card_pos_iff.mpr ⟨q0⟩
    omega
  omega

lemma card_quotient_ge {d : ℕ} (E : List (Fin d × Fin d)) :
    d ≤ Fintype.card (Quotient (edgeSetoid E)) + E.length := by
  induction E with
  | nil =>
    have hbij : Function.Bijective (Quotient.mk (edgeSetoid ([] : List (Fin d × Fin d)))) := by
      constructor
      · intro a b hab
        have h : Relation.EqvGen (fun x y : Fin d => (x, y) ∈ ([] : List (Fin d × Fin d))) a b :=
          Quotient.exact hab
        clear hab
        induction h with
        | rel _ _ hmem => simp at hmem
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      · exact Quotient.mk_surjective
    have hcard : Fintype.card (Quotient (edgeSetoid ([] : List (Fin d × Fin d)))) = d := by
      calc Fintype.card (Quotient (edgeSetoid ([] : List (Fin d × Fin d))))
          = Fintype.card (Fin d) := (Fintype.card_of_bijective hbij).symm
        _ = d := Fintype.card_fin d
    simp [hcard]
  | cons e E ih =>
    have hstep := card_quotient_cons_le e E
    simp only [List.length_cons]
    omega

/-- If `E.length + 1 < d`, there exist two vertices in `Fin d` in different equivalence classes. -/
lemma exists_not_edgeEqv_of_length_lt {d : ℕ} (E : List (Fin d × Fin d))
    (hE : E.length + 1 < d) :
    ∃ x y : Fin d, ¬ (edgeSetoid E).r x y := by
  have hge := card_quotient_ge E
  have h2 : 2 ≤ Fintype.card (Quotient (edgeSetoid E)) := by omega
  have hnt : Nontrivial (Quotient (edgeSetoid E)) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q1, q2, hne⟩ := hnt
  induction q1 using Quotient.ind with
  | _ x =>
    induction q2 using Quotient.ind with
    | _ y =>
      refine ⟨x, y, fun hxy => hne (Quotient.sound hxy)⟩

/-- Helper: count of pairs `(a, b)` with `a < b < d` and `(a + b) % d = c % d`. -/
lemma card_matching_mod (d c : ℕ) (hd : 0 < d) :
    let S := (Finset.univ : Finset (Fin d)).filter
      (fun a => a.val < (c % d + d - a.val) % d)
    S.card ≤ d / 2 ∧ (d % 2 = 0 → c % 2 = 0 → S.card + 1 ≤ d / 2) := by
  intro S
  let f : Fin d → Fin d := fun a => ⟨(c % d + d - a.val) % d, Nat.mod_lt _ hd⟩
  have hf_inv : ∀ a : Fin d, f (f a) = a := by
    intro a
    apply Fin.ext
    dsimp [f]
    have ha : a.val < d := a.isLt
    have hc : c % d < d := Nat.mod_lt _ hd
    by_cases h1 : a.val ≤ c % d
    · have h2 : (c % d + d - a.val) % d = c % d - a.val := by
        have : c % d + d - a.val = (c % d - a.val) + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have : c % d + d - (c % d - a.val) = a.val + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have h2 : (c % d + d - a.val) % d = c % d + d - a.val := Nat.mod_eq_of_lt (by omega)
      rw [h2]
      have : c % d + d - (c % d + d - a.val) = a.val := by omega
      rw [this, Nat.mod_eq_of_lt ha]
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro a haS haImg
    rw [Finset.mem_image] at haImg
    rcases haImg with ⟨b, hbS, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS
    have hfb : (f (f b)).val = b.val := congrArg Fin.val (hf_inv b)
    dsimp [f] at haS hbS hfb
    omega
  have hcard_img : (S.image f).card = S.card :=
    Finset.card_image_of_injective S (Function.Involutive.injective hf_inv)
  have h2S : 2 * S.card ≤ d := by
    have hu : (S ∪ S.image f).card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hcard_img, Finset.card_fin] at hu
    omega
  refine ⟨by omega, fun hd_even hc_even => ?_⟩
  have hc_mod_even : (c % d) % 2 = 0 := by
    have hq : d * (c / d) + c % d = c := Nat.div_add_mod c d
    have hmul : (d * (c / d)) % 2 = 0 := by rw [Nat.mul_mod, hd_even]; simp
    omega
  let a0 : Fin d := ⟨(c % d) / 2, by have := Nat.mod_lt c hd; omega⟩
  let a1 : Fin d := ⟨(c % d) / 2 + d / 2, by have := Nat.mod_lt c hd; omega⟩
  have hne01 : a0 ≠ a1 := by intro h; simp [a0, a1, Fin.ext_iff] at h; omega
  have hfix : ∀ a : Fin d, f a = a → a ∉ S ∪ S.image f := by
    intro a hfa hmem
    rcases Finset.mem_union.mp hmem with haS | haImg
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS
      have : (f a).val = a.val := congrArg Fin.val hfa
      dsimp [f] at this; omega
    · rcases Finset.mem_image.mp haImg with ⟨b, hbS, hfb⟩
      have hba : b = a := by
        have := congrArg f hfb
        rw [hf_inv, hfa] at this; exact this
      subst hba
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbS
      have : (f b).val = b.val := congrArg Fin.val hfa
      dsimp [f] at this; omega
  have hfa0 : f a0 = a0 := by
    apply Fin.ext; dsimp [f, a0]
    have hlt : c % d < d := Nat.mod_lt c hd
    have : c % d + d - c % d / 2 = c % d / 2 + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hfa1 : f a1 = a1 := by
    apply Fin.ext; dsimp [f, a1]
    have hlt : c % d < d := Nat.mod_lt c hd
    have : c % d + d - (c % d / 2 + d / 2) = c % d / 2 + d / 2 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hsub : S ∪ S.image f ⊆ (Finset.univ : Finset (Fin d)) \ {a0, a1} := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hfix a0 hfa0 (h ▸ hx), fun h => hfix a1 hfa1 (h ▸ hx)⟩
  have hcard_le := Finset.card_le_card hsub
  have hsdiff : ((Finset.univ : Finset (Fin d)) \ {a0, a1}).card + ({a0, a1} : Finset (Fin d)).card =
      (Finset.univ : Finset (Fin d)).card := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hcard_le
  rw [Finset.card_fin, Finset.card_pair hne01] at hsdiff
  omega

/-- If `d = n - m ≥ k + 2`, then `tripleSubgroup n m k ≠ ⊤`. -/
lemma gap_ge_k_add_two_ne_top {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (hd_ge : k + 2 ≤ n - m) :
    tripleSubgroup n m k hm hkm ≠ ⊤ := by
  let d := n - m
  have hd_pos : 0 < d := by omega
  have hdn : d < n := by omega
  by_cases hall_even : d = k + 2 ∧ k % 2 = 0 ∧ n % 2 = 0
  · rcases hall_even with ⟨hd_eq, hk_even, hn_even⟩
    have hm_even : m % 2 = 0 := by omega
    exact all_even_ne_top hk hkm hm hn_even hm_even hk_even
  let f1 : Fin d → Fin d := fun a => ⟨((n - 1) % d + d - a.val) % d, Nat.mod_lt _ hd_pos⟩
  let S1 : Finset (Fin d) := Finset.univ.filter (fun a => a.val < (f1 a).val)
  let E1 : List (Fin d × Fin d) := S1.toList.map (fun a => (a, f1 a))
  let S2 : Finset (Fin d) := Finset.univ.filter (fun j => 2 * j.val + 1 < k)
  let f2 : Fin d → Fin d := fun j => ⟨(k - 1 - j.val) % d, Nat.mod_lt _ hd_pos⟩
  let E2 : List (Fin d × Fin d) := S2.toList.map (fun j => (j, f2 j))
  let E := E1 ++ E2
  have hS1 := card_matching_mod d (n - 1) hd_pos
  have hE1_len : E1.length = S1.card := by simp [E1]
  have hE2_len : E2.length = S2.card := by simp [E2]
  have hS2_le : S2.card ≤ k / 2 := by
    have hsub : S2 ⊆ (Finset.range (k / 2)).attach.image
        (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      intro j hj
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_image]
      refine ⟨⟨j.val, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    calc S2.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.range (k / 2)).attach.card := Finset.card_image_le
      _ = k / 2 := by rw [Finset.card_attach, Finset.card_range]
  have hE_lt : E.length + 1 < d := by
    have hlen : E.length = S1.card + S2.card := by simp [E, hE1_len, hE2_len]
    rw [hlen]
    have hS1_le : S1.card ≤ d / 2 := hS1.1
    by_cases hdk : d = k + 2
    · by_cases hk_even : k % 2 = 0
      · have hn_odd : n % 2 = 1 := by
          by_contra h
          exact hall_even ⟨hdk, hk_even, by omega⟩
        have hd_even : d % 2 = 0 := by omega
        have hc_even : (n - 1) % 2 = 0 := by omega
        have hS1_strict : S1.card + 1 ≤ d / 2 := hS1.2 hd_even hc_even
        omega
      · omega
    · omega
  obtain ⟨x0, y0, hxy0⟩ := exists_not_edgeEqv_of_length_lt E hE_lt
  have hf1_eqv : ∀ a : Fin d, (edgeSetoid E).r a (f1 a) := by
    intro a
    by_cases hlt : a.val < (f1 a).val
    · apply Relation.EqvGen.rel
      rw [List.mem_append]
      left
      rw [List.mem_map]
      refine ⟨a, Finset.mem_toList.mpr ?_, rfl⟩
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · by_cases heq : a.val = (f1 a).val
      · have : a = f1 a := Fin.ext heq
        rw [← this]
      · have hgt : (f1 a).val < a.val := by omega
        have hinv : f1 (f1 a) = a := by
          apply Fin.ext; dsimp [f1]
          have ha : a.val < d := a.isLt
          have hc : (n - 1) % d < d := Nat.mod_lt _ hd_pos
          by_cases h1 : a.val ≤ (n - 1) % d
          · have h2 : ((n - 1) % d + d - a.val) % d = (n - 1) % d - a.val := by
              have : (n - 1) % d + d - a.val = ((n - 1) % d - a.val) + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have : (n - 1) % d + d - ((n - 1) % d - a.val) = a.val + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          · have h2 : ((n - 1) % d + d - a.val) % d = (n - 1) % d + d - a.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h2]
            have : (n - 1) % d + d - ((n - 1) % d + d - a.val) = a.val := by omega
            rw [this, Nat.mod_eq_of_lt ha]
        apply Relation.EqvGen.symm
        apply Relation.EqvGen.rel
        rw [List.mem_append]
        left
        rw [List.mem_map]
        refine ⟨f1 a, Finset.mem_toList.mpr ?_, ?_⟩
        · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, hinv, hgt]
        · rw [hinv]
  have hf2_eqv : ∀ j : Fin d, j.val < k → (edgeSetoid E).r j (f2 j) := by
    intro j hj
    by_cases hlt : 2 * j.val + 1 < k
    · apply Relation.EqvGen.rel
      rw [List.mem_append]
      right
      rw [List.mem_map]
      refine ⟨j, Finset.mem_toList.mpr ?_, rfl⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · by_cases heq : 2 * j.val + 1 = k
      · have hfj : f2 j = j := by
          apply Fin.ext; dsimp [f2]
          rw [show k - 1 - j.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        rw [hfj]
      · have hgt : 2 * (k - 1 - j.val) + 1 < k := by omega
        let j' : Fin d := ⟨k - 1 - j.val, by omega⟩
        have hfj : f2 j = j' := by
          apply Fin.ext; dsimp [f2, j']
          exact Nat.mod_eq_of_lt (by omega)
        have hfj' : f2 j' = j := by
          apply Fin.ext; dsimp [f2, j']
          rw [show k - 1 - (k - 1 - j.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        rw [hfj]
        apply Relation.EqvGen.symm
        apply Relation.EqvGen.rel
        rw [List.mem_append]
        right
        rw [List.mem_map]
        refine ⟨j', Finset.mem_toList.mpr ?_, ?_⟩
        · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, j', hgt]
        · rw [hfj']
  have hmod_sub : ∀ (L : ℕ) (a : ℕ), a < L → L % d = n % d →
      (L - 1 - a) % d = ((n - 1) % d + d - a % d) % d := by
    intro L a ha hLmod
    have hd1 : (L - 1) % d = (n - 1) % d := by
      have h1 : (L - 1 + 1) % d = (n - 1 + 1) % d := by
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega), hLmod]
      have hL1 := Nat.mod_lt (L - 1) hd_pos
      have hn1 := Nat.mod_lt (n - 1) hd_pos
      have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod (L - 1) 1 d, Nat.add_mod (n - 1) 1 d, h1d] at h1
      by_cases hA : (L - 1) % d + 1 < d <;> by_cases hB : (n - 1) % d + 1 < d
      · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1; omega
      · have hB' : (n - 1) % d + 1 = d := by omega
        rw [hB', Nat.mod_self, Nat.mod_eq_of_lt hA] at h1; omega
      · have hA' : (L - 1) % d + 1 = d := by omega
        rw [hA', Nat.mod_self, Nat.mod_eq_of_lt hB] at h1; omega
      · omega
    have h1 : ((L - 1 - a) % d + a % d) % d = (n - 1) % d := by
      rw [← Nat.add_mod, Nat.sub_add_cancel (by omega), hd1]
    have hlt1 : (L - 1 - a) % d < d := Nat.mod_lt _ hd_pos
    have hlt2 : a % d < d := Nat.mod_lt _ hd_pos
    have hlt3 : (n - 1) % d < d := Nat.mod_lt _ hd_pos
    by_cases hcase : (L - 1 - a) % d + a % d < d
    · rw [Nat.mod_eq_of_lt hcase] at h1
      have : (n - 1) % d + d - a % d = (L - 1 - a) % d + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    · have hsub2 : ((L - 1 - a) % d + a % d) % d = (L - 1 - a) % d + a % d - d := by
        have hsplit : (L - 1 - a) % d + a % d = ((L - 1 - a) % d + a % d - d) + d := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub2] at h1
      have : (n - 1) % d + d - a % d = (L - 1 - a) % d := by omega
      rw [this, Nat.mod_eq_of_lt hlt1]
  let P : Fin n → Prop := fun i => (edgeSetoid E).r ⟨i.val % d, Nat.mod_lt _ hd_pos⟩ x0
  have hP_gen : ∀ g ∈ ({pRev n n le_rfl, pRev n m (Nat.le_of_lt hm),
      pRev n k (Nat.le_of_lt (lt_trans hkm hm))} : Set (Equiv.Perm (Fin n))),
      ∀ i : Fin n, P i ↔ P (g i) := by
    intro g hg i
    have hiff_of_rel : ∀ j : Fin n,
        (edgeSetoid E).r ⟨i.val % d, Nat.mod_lt _ hd_pos⟩ ⟨j.val % d, Nat.mod_lt _ hd_pos⟩ →
        (P i ↔ P j) := by
      intro j hij
      exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hij) h,
             fun h => Relation.EqvGen.trans _ _ _ hij h⟩
    rcases hg with rfl | rfl | rfl
    · apply hiff_of_rel
      have hval : (pRev n n le_rfl i).val % d = (f1 ⟨i.val % d, Nat.mod_lt _ hd_pos⟩).val := by
        rw [pRev_apply_lt le_rfl i i.isLt]
        exact hmod_sub n i.val i.isLt rfl
      have hfin : (⟨(pRev n n le_rfl i).val % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
          f1 ⟨i.val % d, Nat.mod_lt _ hd_pos⟩ := Fin.ext hval
      rw [hfin]
      exact hf1_eqv _
    · by_cases hi : i.val < m
      · apply hiff_of_rel
        have hmmod : m % d = n % d := by
          have : n = m + d := by omega
          rw [this, Nat.add_mod_right]
        have hval : (pRev n m (Nat.le_of_lt hm) i).val % d =
            (f1 ⟨i.val % d, Nat.mod_lt _ hd_pos⟩).val := by
          rw [pRev_apply_lt (Nat.le_of_lt hm) i hi]
          exact hmod_sub m i.val hi hmmod
        have hfin : (⟨(pRev n m (Nat.le_of_lt hm) i).val % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
            f1 ⟨i.val % d, Nat.mod_lt _ hd_pos⟩ := Fin.ext hval
        rw [hfin]
        exact hf1_eqv _
      · rw [pRev_apply_ge (Nat.le_of_lt hm) i (by omega)]
    · by_cases hi : i.val < k
      · apply hiff_of_rel
        have hid : i.val % d = i.val := Nat.mod_eq_of_lt (by omega)
        have hval : (pRev n k (Nat.le_of_lt (lt_trans hkm hm)) i).val % d =
            (f2 ⟨i.val % d, Nat.mod_lt _ hd_pos⟩).val := by
          rw [pRev_apply_lt (Nat.le_of_lt (lt_trans hkm hm)) i hi]
          dsimp [f2]; rw [hid]
        have hfin : (⟨(pRev n k (Nat.le_of_lt (lt_trans hkm hm)) i).val % d,
            Nat.mod_lt _ hd_pos⟩ : Fin d) = f2 ⟨i.val % d, Nat.mod_lt _ hd_pos⟩ := Fin.ext hval
        rw [hfin]
        exact hf2_eqv ⟨i.val % d, Nat.mod_lt _ hd_pos⟩ (by dsimp; rw [hid]; exact hi)
      · rw [pRev_apply_ge (Nat.le_of_lt (lt_trans hkm hm)) i (by omega)]
  exact ne_top_of_invariant_subset P
    (fun g hg i hi => (closure_preserves_pred_iff P hP_gen g hg i).mp hi)
    ⟨x0.val, lt_trans x0.isLt hdn⟩ ⟨y0.val, lt_trans y0.isLt hdn⟩
    (by
      dsimp [P]
      have hx : (⟨x0.val % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = x0 :=
        Fin.ext (Nat.mod_eq_of_lt x0.isLt)
      rw [hx])
    (by
      dsimp [P]
      have hy : (⟨y0.val % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = y0 :=
        Fin.ext (Nat.mod_eq_of_lt y0.isLt)
      rw [hy]
      exact fun h => hxy0 (Relation.EqvGen.symm _ _ h))

/-- Part 1 (Upper bound): for all `k ≥ 2` and `n > k + 1`, `middleCount k n ≤ bound`. -/
theorem middleCount_le_bound {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 < n) :
    Nat.card {m : Fin n //
      ∃ hkm : k < m.val, tripleSubgroup n m.val k m.isLt hkm = ⊤} ≤
      if k % 2 = 0 then k + 1 else (k + 1) / 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := (Finset.univ : Finset (Fin n)).filter
    (fun m => ∃ hkm : k < m.val, tripleSubgroup n m.val k m.isLt hkm = ⊤)
  change S.card ≤ _
  have hS_bound : ∀ m ∈ S, n - (k + 1) ≤ m.val ∧ (k % 2 = 1 → m.val % 2 = 0) := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨hkm, htop⟩
    constructor
    · by_contra hlt
      have hd : k + 2 ≤ n - m.val := by omega
      exact gap_ge_k_add_two_ne_top hk hkm m.isLt hd htop
    · intro hk_odd
      by_contra hm_ne
      have hm_odd : m.val % 2 = 1 := by omega
      exact odd_k_odd_m_ne_top hk hkm m.isLt hk_odd hm_odd htop
  by_cases hk_even : k % 2 = 0
  · simp only [hk_even, ↓reduceIte]
    have hsub : S.image Fin.val ⊆ Finset.Ico (n - (k + 1)) n := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hmS, rfl⟩
      exact Finset.mem_Ico.mpr ⟨(hS_bound m hmS).1, m.isLt⟩
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.Ico (n - (k + 1)) n).card := Finset.card_le_card hsub
      _ = n - (n - (k + 1)) := Nat.card_Ico _ _
      _ = k + 1 := by omega
  · simp only [hk_even, ↓reduceIte]
    have hk_odd : k % 2 = 1 := by omega
    have hsub : S.image (fun m : Fin n => (m.val - (n - (k + 1))) / 2) ⊆
        Finset.range ((k + 1) / 2) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hmS, rfl⟩
      rw [Finset.mem_range]
      have h1 := (hS_bound m hmS).1
      have h2 := m.isLt
      omega
    have hinj : Set.InjOn (fun m : Fin n => (m.val - (n - (k + 1))) / 2) S := by
      intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      have h1a := (hS_bound m1 hm1).1
      have h1b := (hS_bound m1 hm1).2 hk_odd
      have h2a := (hS_bound m2 hm2).1
      have h2b := (hS_bound m2 hm2).2 hk_odd
      apply Fin.ext
      omega
    calc S.card = (S.image (fun m : Fin n => (m.val - (n - (k + 1))) / 2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((k + 1) / 2)).card := Finset.card_le_card hsub
      _ = (k + 1) / 2 := Finset.card_range _

/-! Part 2.1: CRT + Dirichlet prime selection -/

lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show a % m = b % m from h, ← Nat.gcd_rec,
    Nat.gcd_comm]
  exact hb

lemma dvd_of_add_mod_eq {a b d : ℕ} (h : (a + b) % d = a % d) : d ∣ b := by
  have h1 : a + b ≡ a + 0 [MOD d] := by simpa [Nat.ModEq] using h
  have h2 : b ≡ 0 [MOD d] := Nat.ModEq.add_left_cancel' a h1
  exact Nat.dvd_of_mod_eq_zero h2

lemma list_prod_odd_and_pos :
    ∀ L : List ℕ, (∀ q ∈ L, Nat.Prime q ∧ q ≠ 2) → L.prod % 2 = 1 ∧ 0 < L.prod := by
  intro L
  induction L with
  | nil => intro _; exact ⟨rfl, Nat.one_pos⟩
  | cons q L ih =>
    intro hpr
    have hq := hpr q (List.mem_cons_self ..)
    have hq_odd : q % 2 = 1 := by
      rcases hq.1.eq_two_or_odd with rfl | h
      · exact absurd rfl hq.2
      · exact h
    have hq_pos : 0 < q := hq.1.pos
    have ⟨hL_odd, hL_pos⟩ := ih (fun r hr => hpr r (List.mem_cons_of_mem q hr))
    rw [List.prod_cons]
    refine ⟨?_, Nat.mul_pos hq_pos hL_pos⟩
    rw [Nat.mul_mod, hq_odd, hL_odd]

lemma prime_coprime_list_prod {q : ℕ} (hq : Nat.Prime q) :
    ∀ L : List ℕ, q ∉ L → (∀ r ∈ L, Nat.Prime r) → q.Coprime L.prod := by
  intro L
  induction L with
  | nil => intro _ _; exact Nat.coprime_one_right q
  | cons r L ih =>
    intro hnot hpr
    rw [List.mem_cons, not_or] at hnot
    rw [List.prod_cons]
    have hr : Nat.Prime r := hpr r (List.mem_cons_self ..)
    have hqr : q.Coprime r := (hq.coprime_iff_not_dvd).mpr (fun hdvd =>
      hnot.1 ((Nat.prime_dvd_prime_iff_eq hq hr).mp hdvd))
    exact hqr.mul_right (ih hnot.2 (fun s hs => hpr s (List.mem_cons_of_mem r hs)))

lemma exists_crt_odd_primes (k : ℕ) :
    ∀ L : List ℕ, L.Nodup → (∀ q ∈ L, Nat.Prime q ∧ q ≠ 2) →
      ∃ a : ℕ, a.Coprime L.prod ∧ ∀ q ∈ L, a % q ≠ k % q := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨1, Nat.coprime_one_right 1, by simp⟩
  | cons q L ih =>
    intro hnd hpr
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hq_not_mem, hndL⟩
    have hq_pr : Nat.Prime q := (hpr q (List.mem_cons_self ..)).1
    have hq_ne2 : q ≠ 2 := (hpr q (List.mem_cons_self ..)).2
    have hq_ge3 : 3 ≤ q := by have := hq_pr.two_le; omega
    have hL_pr : ∀ r ∈ L, Nat.Prime r ∧ r ≠ 2 := fun r hr => hpr r (List.mem_cons_of_mem q hr)
    obtain ⟨a, haL, hL_mod⟩ := ih hndL hL_pr
    have hq_cop : q.Coprime L.prod :=
      prime_coprime_list_prod hq_pr L hq_not_mem (fun r hr => (hL_pr r hr).1)
    let rq : ℕ := if k % q = 1 then 2 else 1
    have hrq_cop : rq.Coprime q := by
      rw [Nat.coprime_comm, hq_pr.coprime_iff_not_dvd]
      intro hdvd
      have hle := Nat.le_of_dvd (by dsimp [rq]; split_ifs <;> omega) hdvd
      dsimp [rq] at hle
      split_ifs at hle <;> omega
    have hrq_ne : rq % q ≠ k % q := by
      dsimp [rq]
      split_ifs with h1
      · rw [Nat.mod_eq_of_lt (by omega), h1]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; exact Ne.symm h1
    let res := Nat.chineseRemainder hq_cop rq a
    refine ⟨res.1, ?_, ?_⟩
    · rw [List.prod_cons]
      exact (coprime_of_modEq res.2.1 hrq_cop).mul_right (coprime_of_modEq res.2.2 haL)
    · intro r hr
      rw [List.mem_cons] at hr
      rcases hr with rfl | hrL
      · rw [show res.1 % r = rq % r from res.2.1]
        exact hrq_ne
      · have hrdvd : r ∣ L.prod := List.dvd_prod hrL
        have hmod : res.1 % r = a % r := Nat.ModEq.of_dvd hrdvd res.2.2
        rw [hmod]
        exact hL_mod r hrL

lemma exists_good_prime {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : ℕ, 10 * k ^ 5 + 100 < p ∧ Nat.Prime p ∧ p % 4 = 3 ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ k + 1 → (k % 2 = 1 → d % 2 = 1) → Nat.Coprime (p - k) d := by
  let L : List ℕ := (List.range (k + 2)).filter (fun q => decide (Nat.Prime q ∧ q ≠ 2))
  have hL_nd : L.Nodup := List.Nodup.filter _ List.nodup_range
  have hL_pr : ∀ q ∈ L, Nat.Prime q ∧ q ≠ 2 := by
    intro q hq
    rw [List.mem_filter] at hq
    exact of_decide_eq_true hq.2
  obtain ⟨a, haL, hL_mod⟩ := exists_crt_odd_primes k L hL_nd hL_pr
  have ⟨hM_odd, hM_pos⟩ := list_prod_odd_and_pos L hL_pr
  have h4_cop : (4 : ℕ).Coprime L.prod := by
    have h2 : (2 : ℕ).Coprime L.prod := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this]
    exact h2.mul_left h2
  let res := Nat.chineseRemainder h4_cop 3 a
  have hres_cop : res.1.Coprime (4 * L.prod) := by
    have h34 : (3 : ℕ).Coprime 4 := by decide
    exact (coprime_of_modEq res.2.1 h34).mul_right (coprime_of_modEq res.2.2 haL)
  have hQ_ne : 4 * L.prod ≠ 0 := by omega
  obtain ⟨p, hp_gt, hp_pr, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (10 * k ^ 5 + 100) hQ_ne hres_cop
  have hp4 : p % 4 = 3 := by
    have h1 : p ≡ res.1 [MOD 4] := Nat.ModEq.of_dvd (dvd_mul_right 4 L.prod) hp_mod
    have h2 : p ≡ 3 [MOD 4] := h1.trans res.2.1
    exact h2
  refine ⟨p, hp_gt, hp_pr, hp4, ?_⟩
  intro d hd1 hdk hodd
  by_contra hncop
  have hgcd_gt : 1 < Nat.gcd (p - k) d := by
    have hne : Nat.gcd (p - k) d ≠ 1 := hncop
    have hpos : 0 < Nat.gcd (p - k) d := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (p - k) d ≠ 1)
  have hq_pk : q ∣ p - k := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
  have hq_d : q ∣ d := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
  have hq_le : q ≤ k + 1 := le_trans (Nat.le_of_dvd (by omega) hq_d) hdk
  by_cases hq2 : q = 2
  · subst hq2
    by_cases hk_odd : k % 2 = 1
    · have hd_odd := hodd hk_odd
      omega
    · have hk_even : k % 2 = 0 := by omega
      have hp_ge : k ≤ p := by
        have : k ≤ 10 * k ^ 5 + 100 := by
          have : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k
          omega
        omega
      omega
  · have hqL : q ∈ L := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, decide_eq_true ⟨hq_pr, hq2⟩⟩
    have hq_dvd_M : q ∣ L.prod := List.dvd_prod hqL
    have hp_mod_q : p % q = a % q := by
      have h1 : p ≡ res.1 [MOD L.prod] := Nat.ModEq.of_dvd (dvd_mul_left L.prod 4) hp_mod
      have h2 : p ≡ a [MOD L.prod] := h1.trans res.2.2
      exact Nat.ModEq.of_dvd hq_dvd_M h2
    have hpk_mod : p % q = k % q := by
      have hp_ge : k ≤ p := by
        have : k ≤ 10 * k ^ 5 + 100 := by
          have : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k
          omega
        omega
      rcases hq_pk with ⟨t, ht⟩
      have hp_eq : p = k + q * t := by omega
      rw [hp_eq, Nat.add_mul_mod_self_left]
    exact hL_mod q hqL (hp_mod_q.symm.trans hpk_mod)

/-! Part 2.2: Sigma arithmetic and transitivity -/

lemma perm_inv_apply {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x

lemma perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x


def sigmaPerm (p d : ℕ) (hd : d < p) : Equiv.Perm (Fin p) :=
  pRev p p le_rfl * pRev p (p - d) (by omega)

lemma sigmaPerm_mem {p m k : ℕ} (hm : m < p) (hkm : k < m) :
    sigmaPerm p (p - m) (by omega) ∈ tripleSubgroup p m k hm hkm := by
  dsimp [sigmaPerm, tripleSubgroup]
  have hrp : pRev p p le_rfl ∈ Subgroup.closure {
      pRev p p le_rfl, pRev p m (Nat.le_of_lt hm),
      pRev p k (Nat.le_of_lt (lt_trans hkm hm))} :=
    Subgroup.subset_closure (by simp)
  have hrm : pRev p (p - (p - m)) (by omega) ∈ Subgroup.closure {
      pRev p p le_rfl, pRev p m (Nat.le_of_lt hm),
      pRev p k (Nat.le_of_lt (lt_trans hkm hm))} := by
    have : pRev p (p - (p - m)) (by omega) = pRev p m (Nat.le_of_lt hm) := by
      congr 1; omega
    rw [this]
    exact Subgroup.subset_closure (by simp)
  exact Subgroup.mul_mem _ hrp hrm

lemma sigmaPerm_apply_lt {p d : ℕ} (hd : d < p) (x : Fin p) (hx : x.val < p - d) :
    (sigmaPerm p d hd x).val = x.val + d := by
  change (pRev p p le_rfl (pRev p (p - d) (by omega) x)).val = x.val + d
  have h1 : (pRev p (p - d) (by omega) x).val = p - d - 1 - x.val :=
    pRev_apply_lt (by omega) x hx
  rw [pRev_apply_lt le_rfl _ (pRev p (p - d) (by omega) x).isLt, h1]
  omega

lemma sigmaPerm_apply_ge {p d : ℕ} (hd : d < p) (x : Fin p) (hx : p - d ≤ x.val) :
    (sigmaPerm p d hd x).val = p - 1 - x.val := by
  change (pRev p p le_rfl (pRev p (p - d) (by omega) x)).val = p - 1 - x.val
  rw [pRev_apply_ge (by omega) x hx, pRev_apply_lt le_rfl x x.isLt]

lemma sigmaPerm_pow_add {p d : ℕ} (hd : d < p) :
    ∀ (t : ℕ) (x : Fin p), x.val + t * d < p →
      ((sigmaPerm p d hd ^ t) x).val = x.val + t * d := by
  intro t
  induction t with
  | zero => intro x _; simp
  | succ t ih =>
    intro x hxt
    have hmul : (t + 1) * d = t * d + d := by ring
    have hprev : x.val + t * d < p := by omega
    rw [pow_succ', Equiv.Perm.mul_apply]
    have h1 := ih x hprev
    have hlt : ((sigmaPerm p d hd ^ t) x).val < p - d := by
      rw [h1]; omega
    rw [sigmaPerm_apply_lt hd _ hlt, h1]
    ring

lemma sigmaPerm_pow_q_add_one_F {p d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p)
    (x : Fin p) (hx : x.val % d < p % d) :
    ((sigmaPerm p d hdp ^ (p / d + 1)) x).val =
      (x.val / d) * d + (p % d - 1 - x.val % d) := by
  let q := p / d
  let r := p % d
  let a := x.val / d
  let j := x.val % d
  have hp_eq : p = q * d + r := by
    have := Nat.div_add_mod p d; dsimp [q, r]; linarith
  have hx_eq : x.val = a * d + j := by
    have := Nat.div_add_mod x.val d; dsimp [a, j]; linarith
  have ha_le : a ≤ q := Nat.div_le_div_right (Nat.le_of_lt x.isLt)
  have h1 : ((sigmaPerm p d hdp ^ (q - a)) x).val = q * d + j := by
    have hlt : x.val + (q - a) * d < p := by
      have : x.val + (q - a) * d = q * d + j := by
        rw [hx_eq]; zify [ha_le]; ring
      omega
    rw [sigmaPerm_pow_add hdp (q - a) x hlt]
    rw [hx_eq]; zify [ha_le]; ring
  have hge : p - d ≤ ((sigmaPerm p d hdp ^ (q - a)) x).val := by
    rw [h1]
    have : r < d := Nat.mod_lt p (by omega)
    omega
  have h2 : ((sigmaPerm p d hdp ^ (q - a + 1)) x).val = r - 1 - j := by
    rw [pow_succ', Equiv.Perm.mul_apply, sigmaPerm_apply_ge hdp _ hge, h1]
    omega
  have hsum : q + 1 = a + (q - a + 1) := by omega
  rw [show p / d + 1 = a + (q - a + 1) from hsum, pow_add, Equiv.Perm.mul_apply]
  have hlt2 : ((sigmaPerm p d hdp ^ (q - a + 1)) x).val + a * d < p := by
    rw [h2]
    have : a * d ≤ q * d := Nat.mul_le_mul_right d ha_le
    omega
  rw [sigmaPerm_pow_add hdp a _ hlt2, h2]
  ring

lemma sigmaPerm_pow_two_q_add_one_F {p d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p)
    (x : Fin p) (hx : x.val % d < p % d) :
    (sigmaPerm p d hdp ^ (2 * (p / d + 1))) x = x := by
  have h2 : 2 * (p / d + 1) = (p / d + 1) + (p / d + 1) := by omega
  rw [h2, pow_add, Equiv.Perm.mul_apply]
  let y := (sigmaPerm p d hdp ^ (p / d + 1)) x
  have hy_val : y.val = (x.val / d) * d + (p % d - 1 - x.val % d) :=
    sigmaPerm_pow_q_add_one_F hd1 hdp x hx
  have hr_lt : p % d < d := Nat.mod_lt p (by omega)
  have hj_lt : p % d - 1 - x.val % d < d := by omega
  have hy_mod : y.val % d = p % d - 1 - x.val % d := by
    rw [hy_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
  have hy_div : y.val / d = x.val / d := by
    rw [hy_val, Nat.mul_comm (x.val / d) d, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hj_lt, add_zero]
  have hy_F : y.val % d < p % d := by rw [hy_mod]; omega
  apply Fin.ext
  rw [sigmaPerm_pow_q_add_one_F hd1 hdp y hy_F, hy_div, hy_mod]
  have := Nat.div_add_mod x.val d
  have hmul : x.val / d * d = d * (x.val / d) := Nat.mul_comm _ _
  omega

lemma sigmaPerm_pow_q_M {p d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p)
    (x : Fin p) (hx : p % d ≤ x.val % d) :
    ((sigmaPerm p d hdp ^ (p / d)) x).val =
      (x.val / d) * d + (d + p % d - 1 - x.val % d) := by
  let q := p / d
  let r := p % d
  let a := x.val / d
  let j := x.val % d
  have hp_eq : p = q * d + r := by
    have := Nat.div_add_mod p d; dsimp [q, r]; linarith
  have hx_eq : x.val = a * d + j := by
    have := Nat.div_add_mod x.val d; dsimp [a, j]; linarith
  have hj_lt : j < d := Nat.mod_lt x.val (by omega)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_lt hdp) (by omega)
  have ha_lt : a < q := by
    by_contra hge
    have h1 : q * d ≤ a * d := Nat.mul_le_mul_right d (by omega)
    have h2 : p ≤ x.val := by omega
    exact not_lt_of_ge h2 x.isLt
  have h1 : ((sigmaPerm p d hdp ^ (q - 1 - a)) x).val = (q - 1) * d + j := by
    have hlt : x.val + (q - 1 - a) * d < p := by
      have : x.val + (q - 1 - a) * d = (q - 1) * d + j := by
        rw [hx_eq]; zify [hq_pos, show a ≤ q - 1 by omega]; ring
      have : (q - 1) * d + d = q * d := by zify [hq_pos]; ring
      omega
    rw [sigmaPerm_pow_add hdp (q - 1 - a) x hlt]
    rw [hx_eq]; zify [hq_pos, show a ≤ q - 1 by omega]; ring
  have hge : p - d ≤ ((sigmaPerm p d hdp ^ (q - 1 - a)) x).val := by
    rw [h1]
    have : (q - 1) * d + d = q * d := by zify [hq_pos]; ring
    omega
  have h2 : ((sigmaPerm p d hdp ^ (q - 1 - a + 1)) x).val = d + r - 1 - j := by
    rw [pow_succ', Equiv.Perm.mul_apply, sigmaPerm_apply_ge hdp _ hge, h1]
    have : (q - 1) * d + d = q * d := by zify [hq_pos]; ring
    omega
  have hsum : q = a + (q - 1 - a + 1) := by omega
  rw [show p / d = a + (q - 1 - a + 1) from hsum, pow_add, Equiv.Perm.mul_apply]
  have hlt2 : ((sigmaPerm p d hdp ^ (q - 1 - a + 1)) x).val + a * d < p := by
    rw [h2]
    have h1' : a * d + d ≤ q * d := by
      have : (a + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
      linarith
    omega
  rw [sigmaPerm_pow_add hdp a _ hlt2, h2]
  ring

lemma sigmaPerm_pow_two_q_M {p d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p)
    (x : Fin p) (hx : p % d ≤ x.val % d) :
    (sigmaPerm p d hdp ^ (2 * (p / d))) x = x := by
  have h2 : 2 * (p / d) = p / d + p / d := by omega
  rw [h2, pow_add, Equiv.Perm.mul_apply]
  let y := (sigmaPerm p d hdp ^ (p / d)) x
  have hy_val : y.val = (x.val / d) * d + (d + p % d - 1 - x.val % d) :=
    sigmaPerm_pow_q_M hd1 hdp x hx
  have hj_lt : x.val % d < d := Nat.mod_lt x.val (by omega)
  have hrem_lt : d + p % d - 1 - x.val % d < d := by omega
  have hy_mod : y.val % d = d + p % d - 1 - x.val % d := by
    rw [hy_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hy_div : y.val / d = x.val / d := by
    rw [hy_val, Nat.mul_comm (x.val / d) d, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hrem_lt, add_zero]
  have hy_M : p % d ≤ y.val % d := by rw [hy_mod]; omega
  apply Fin.ext
  rw [sigmaPerm_pow_q_M hd1 hdp y hy_M, hy_div, hy_mod]
  have := Nat.div_add_mod x.val d
  have hmul : x.val / d * d = d * (x.val / d) := Nat.mul_comm _ _
  omega

lemma sigmaPerm_preserves_M {p d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p)
    (x : Fin p) (hx : p % d ≤ x.val % d) :
    p % d ≤ (sigmaPerm p d hdp x).val % d := by
  by_cases hlt : x.val < p - d
  · rw [sigmaPerm_apply_lt hdp x hlt, Nat.add_mod_right]; exact hx
  · rw [sigmaPerm_apply_ge hdp x (by omega)]
    have hq_pos : 1 ≤ p / d := Nat.div_pos (Nat.le_of_lt hdp) (by omega)
    have hp_eq : p = (p / d) * d + p % d := by
      have := Nat.div_add_mod p d; linarith
    have hx_eq : x.val = (x.val / d) * d + x.val % d := by
      have := Nat.div_add_mod x.val d; linarith
    have hrem : p - 1 - x.val < d := by omega
    rw [Nat.mod_eq_of_lt hrem]
    have hj_lt : x.val % d < d := Nat.mod_lt x.val (by omega)
    have hqd : (p / d - 1) * d + d = (p / d) * d := by zify [hq_pos]; ring
    have ha_lt : x.val / d < p / d := by
      by_contra hge
      have h1 : (p / d) * d ≤ (x.val / d) * d := Nat.mul_le_mul_right d (by omega)
      have h2 : p ≤ x.val := by omega
      exact not_lt_of_ge h2 x.isLt
    have ha_ge : p / d - 1 ≤ x.val / d := by
      by_contra hlt2
      have h1 : (x.val / d + 1) * d ≤ (p / d - 1) * d := Nat.mul_le_mul_right d (by omega)
      have h2 : (x.val / d) * d + d ≤ (p / d - 1) * d := by linarith
      omega
    have ha_eq : x.val / d = p / d - 1 := by omega
    have hx_eq2 : x.val = (p / d - 1) * d + x.val % d := by rw [← ha_eq]; exact hx_eq
    omega

lemma sigmaPerm_pow_preserves_M {p d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p) :
    ∀ (t : ℕ) (x : Fin p), p % d ≤ x.val % d →
      p % d ≤ ((sigmaPerm p d hdp ^ t) x).val % d := by
  intro t
  induction t with
  | zero => intro x hx; simpa using hx
  | succ t ih =>
    intro x hx
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact sigmaPerm_preserves_M hd1 hdp _ (ih x hx)

lemma sigmaPerm_pow_ne_self_M {p d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p)
    (x : Fin p) (hx : p % d ≤ x.val % d) (t : ℕ) (ht1 : 1 ≤ t) (htq : t < p / d) :
    (sigmaPerm p d hdp ^ t) x ≠ x := by
  let q := p / d
  let r := p % d
  let a := x.val / d
  let j := x.val % d
  have hp_eq : p = q * d + r := by have := Nat.div_add_mod p d; dsimp [q, r]; linarith
  have hx_eq : x.val = a * d + j := by have := Nat.div_add_mod x.val d; dsimp [a, j]; linarith
  have hj_lt : j < d := Nat.mod_lt x.val (by omega)
  have hq_pos : 1 ≤ q := by omega
  have ha_lt : a < q := by
    by_contra hge
    have : q * d ≤ a * d := Nat.mul_le_mul_right d (by omega)
    have h2 : p ≤ x.val := by omega
    exact not_lt_of_ge h2 x.isLt
  intro heq
  have hval := congrArg Fin.val heq
  by_cases hle : t ≤ q - 1 - a
  · have hlt : x.val + t * d < p := by
      have : (a + t) * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
      have : (q - 1) * d + d = q * d := by zify [hq_pos]; ring
      nlinarith
    rw [sigmaPerm_pow_add hdp t x hlt] at hval
    nlinarith
  · have h1 : ((sigmaPerm p d hdp ^ (q - 1 - a)) x).val = (q - 1) * d + j := by
      have hlt : x.val + (q - 1 - a) * d < p := by
        have : x.val + (q - 1 - a) * d = (q - 1) * d + j := by
          rw [hx_eq]; zify [hq_pos, show a ≤ q - 1 by omega]; ring
        have : (q - 1) * d + d = q * d := by zify [hq_pos]; ring
        omega
      rw [sigmaPerm_pow_add hdp (q - 1 - a) x hlt]
      rw [hx_eq]; zify [hq_pos, show a ≤ q - 1 by omega]; ring
    have hge : p - d ≤ ((sigmaPerm p d hdp ^ (q - 1 - a)) x).val := by
      rw [h1]
      have : (q - 1) * d + d = q * d := by zify [hq_pos]; ring
      omega
    have h2 : ((sigmaPerm p d hdp ^ (q - 1 - a + 1)) x).val = d + r - 1 - j := by
      rw [pow_succ', Equiv.Perm.mul_apply, sigmaPerm_apply_ge hdp _ hge, h1]
      have : (q - 1) * d + d = q * d := by zify [hq_pos]; ring
      omega
    let b := t - (q - 1 - a + 1)
    have ht_eq : t = b + (q - 1 - a + 1) := by omega
    have hb_lt : b < a := by omega
    rw [ht_eq, pow_add, Equiv.Perm.mul_apply] at hval
    have hlt2 : ((sigmaPerm p d hdp ^ (q - 1 - a + 1)) x).val + b * d < p := by
      rw [h2]
      have hbd1 : (b + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
      have hbd2 : b * d + d ≤ q * d := by linarith
      omega
    rw [sigmaPerm_pow_add hdp b _ hlt2, h2] at hval
    have hbd : b * d + d ≤ a * d := by
      have : (b + 1) * d ≤ a * d := Nat.mul_le_mul_right d (by omega)
      linarith
    omega

/-- Transitivity of tripleSubgroup p (p - d) k when Nat.Coprime (p - k) d. -/
lemma tripleSubgroup_transitive {p d k : ℕ} (hk : 2 ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ k + 1)
    (hkp : k + d < p) (hcop : Nat.Coprime (p - k) d) :
    ∀ x y : Fin p, ∃ g ∈ tripleSubgroup p (p - d) k (by omega) (by omega), g x = y := by
  let H := tripleSubgroup p (p - d) k (by omega) (by omega)
  have hdp : d < p := by omega
  let σ := sigmaPerm p d hdp
  have hσ_mem : σ ∈ H := by
    have h := sigmaPerm_mem (p := p) (m := p - d) (k := k) (by omega) (by omega)
    have hsub : d = p - (p - d) := by omega
    convert h using 2
  have hrp_mem : pRev p p le_rfl ∈ H := Subgroup.subset_closure (by simp)
  have hrk_mem : pRev p k (by omega) ∈ H := Subgroup.subset_closure (by simp)
  have horb_mod : ∀ x : Fin p, ∃ g ∈ H, g ⟨x.val % d, lt_trans (Nat.mod_lt _ (by omega)) hdp⟩ = x := by
    intro x
    refine ⟨σ ^ (x.val / d), Subgroup.pow_mem H hσ_mem _, ?_⟩
    apply Fin.ext
    have hlt : x.val % d + (x.val / d) * d < p := by
      have := Nat.div_add_mod x.val d
      have hmul : (x.val / d) * d = d * (x.val / d) := Nat.mul_comm _ _
      omega
    rw [sigmaPerm_pow_add hdp (x.val / d) ⟨x.val % d, _⟩ hlt]
    change x.val % d + (x.val / d) * d = x.val
    have := Nat.div_add_mod x.val d
    have hmul : (x.val / d) * d = d * (x.val / d) := Nat.mul_comm _ _
    omega
  have hstep : ∀ a : ℕ, (had : a < d) → a < k →
      ∃ g ∈ H, g ⟨a, lt_trans had hdp⟩ =
        ⟨(a + (p - k)) % d, lt_trans (Nat.mod_lt _ (by omega)) hdp⟩ := by
    intro a had hak
    let x1 : Fin p := ⟨a, lt_trans had hdp⟩
    let x2 : Fin p := pRev p k (by omega) x1
    let x3 : Fin p := pRev p p le_rfl x2
    have hx2_val : x2.val = k - 1 - a := pRev_apply_lt (by omega) x1 hak
    have hx3_val : x3.val = p - 1 - (k - 1 - a) := by
      rw [pRev_apply_lt le_rfl x2 x2.isLt, hx2_val]
    have hx3_eq : x3.val = a + (p - k) := by omega
    obtain ⟨g0, hg0, hg0_eq⟩ := horb_mod x3
    refine ⟨g0⁻¹ * pRev p p le_rfl * pRev p k (by omega),
      Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.inv_mem H hg0) hrp_mem) hrk_mem, ?_⟩
    change g0⁻¹ x3 = _
    have hinv : g0⁻¹ x3 = ⟨x3.val % d, lt_trans (Nat.mod_lt _ (by omega)) hdp⟩ := by
      conv_lhs => rw [← hg0_eq]
      exact perm_inv_apply _ _
    rw [hinv]
    apply Fin.ext
    dsimp
    rw [hx3_eq]
  let s := p - k
  let b : ℕ → Fin p := fun t => ⟨(k + (t + 1) * s) % d, lt_trans (Nat.mod_lt _ (by omega)) hdp⟩
  have hb_reach : ∀ t : ℕ, t < d → ∃ g ∈ H, g (b 0) = b t := by
    intro t
    induction t with
    | zero => intro _; exact ⟨1, Subgroup.one_mem H, rfl⟩
    | succ t ih =>
      intro htd
      obtain ⟨g1, hg1, hg1_eq⟩ := ih (by omega)
      have hbt_lt_k : (b t).val < k := by
        have hlt_d : (b t).val < d := Nat.mod_lt _ (by omega)
        by_cases hdk_lt : d ≤ k
        · omega
        · have hd_eq : d = k + 1 := by omega
          by_contra hge
          have heq_k : (k + (t + 1) * s) % d = k := by
            change (k + (t + 1) * s) % d < d at hlt_d
            change ¬ (k + (t + 1) * s) % d < k at hge
            omega
          have hmod : (k + (t + 1) * s) % d = k % d := by
            rw [heq_k, Nat.mod_eq_of_lt (by omega)]
          have hdvd : d ∣ (t + 1) * s := dvd_of_add_mod_eq hmod
          have hdvd_t : d ∣ t + 1 := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd_t
          omega
      obtain ⟨g2, hg2, hg2_eq⟩ := hstep (b t).val (Nat.mod_lt _ (by omega)) hbt_lt_k
      refine ⟨g2 * g1, Subgroup.mul_mem H hg2 hg1, ?_⟩
      rw [Equiv.Perm.mul_apply, hg1_eq]
      have hfin : (⟨(b t).val, lt_trans (Nat.mod_lt _ (by omega)) hdp⟩ : Fin p) = b t := Fin.ext rfl
      rw [← hfin, hg2_eq]
      apply Fin.ext
      dsimp [b]
      rw [Nat.mod_add_mod]
      congr 1
      ring
  have hbij : ∀ r : Fin d, ∃ t : Fin d, (b t.val).val = r.val := by
    let f : Fin d → Fin d := fun t => ⟨(k + (t.val + 1) * s) % d, Nat.mod_lt _ (by omega)⟩
    have hinj : Function.Injective f := by
      intro t1 t2 heq
      have hval : (k + (t1.val + 1) * s) % d = (k + (t2.val + 1) * s) % d := congrArg Fin.val heq
      wlog hle : t1.val ≤ t2.val generalizing t1 t2
      · exact (this heq.symm hval.symm (by omega)).symm
      have hsub : k + (t2.val + 1) * s = (k + (t1.val + 1) * s) + (t2.val - t1.val) * s := by
        zify [hle]; ring
      have hmod : ((k + (t1.val + 1) * s) + (t2.val - t1.val) * s) % d =
          (k + (t1.val + 1) * s) % d := by
        rw [← hsub]; exact hval.symm
      have hdvd : d ∣ (t2.val - t1.val) * s := dvd_of_add_mod_eq hmod
      have hdvd_diff : d ∣ t2.val - t1.val := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd
      by_cases h0 : t2.val - t1.val = 0
      · exact Fin.ext (by omega)
      · have := Nat.le_of_dvd (by omega) hdvd_diff
        have := t2.isLt
        omega
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
    intro r
    obtain ⟨t, ht⟩ := hsurj r
    exact ⟨t, congrArg Fin.val ht⟩
  have hall : ∀ x : Fin p, ∃ g ∈ H, g (b 0) = x := by
    intro x
    obtain ⟨t, ht⟩ := hbij ⟨x.val % d, Nat.mod_lt _ (by omega)⟩
    obtain ⟨g1, hg1, hg1_eq⟩ := hb_reach t.val t.isLt
    obtain ⟨g2, hg2, hg2_eq⟩ := horb_mod x
    refine ⟨g2 * g1, Subgroup.mul_mem H hg2 hg1, ?_⟩
    rw [Equiv.Perm.mul_apply, hg1_eq]
    have hbt_eq : b t.val = ⟨x.val % d, lt_trans (Nat.mod_lt _ (by omega)) hdp⟩ := Fin.ext ht
    rw [hbt_eq, hg2_eq]
  intro x y
  obtain ⟨gx, hgx, hgx_eq⟩ := hall x
  obtain ⟨gy, hgy, hgy_eq⟩ := hall y
  refine ⟨gy * gx⁻¹, Subgroup.mul_mem H hgy (Subgroup.inv_mem H hgx), ?_⟩
  rw [Equiv.Perm.mul_apply]
  have hinv : gx⁻¹ x = b 0 := by rw [← hgx_eq, perm_inv_apply]
  rw [hinv, hgy_eq]

/-! Part 2.3: Universal 3-Cycle Lemma and Shrinking Induction -/

def threeCycle {α : Type*} [DecidableEq α] (a b c : α) : Equiv.Perm α :=
  Equiv.swap a c * Equiv.swap a b

lemma threeCycle_apply_a {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (_hac : a ≠ c) :
    threeCycle a b c a = b := by
  dsimp [threeCycle]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hbc]

lemma threeCycle_apply_b {α : Type*} [DecidableEq α] {a b c : α}
    (_hab : a ≠ b) (_hbc : b ≠ c) (_hac : a ≠ c) :
    threeCycle a b c b = c := by
  dsimp [threeCycle]
  rw [Equiv.swap_apply_right, Equiv.swap_apply_left]

lemma threeCycle_apply_c {α : Type*} [DecidableEq α] {a b c : α}
    (_hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle a b c c = a := by
  dsimp [threeCycle]
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc), Equiv.swap_apply_right]

lemma threeCycle_apply_other {α : Type*} [DecidableEq α] {a b c x : α}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    threeCycle a b c x = x := by
  dsimp [threeCycle]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha hc]

lemma perm_swap_conj {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (a b : α) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext x
  change g (Equiv.swap a b (g⁻¹ x)) = Equiv.swap (g a) (g b) x
  by_cases h1 : x = g a
  · rw [h1, perm_inv_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases h2 : x = g b
    · rw [h2, perm_inv_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have h1' : g⁻¹ x ≠ a := fun h => h1 (by rw [← h, perm_apply_inv])
      have h2' : g⁻¹ x ≠ b := fun h => h2 (by rw [← h, perm_apply_inv])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', perm_apply_inv, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma threeCycle_conj {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (a b c : α) :
    g * threeCycle a b c * g⁻¹ = threeCycle (g a) (g b) (g c) := by
  dsimp [threeCycle]
  have h : g * (Equiv.swap a c * Equiv.swap a b) * g⁻¹ =
      (g * Equiv.swap a c * g⁻¹) * (g * Equiv.swap a b * g⁻¹) := by group
  rw [h, perm_swap_conj, perm_swap_conj]

lemma threeCycle_inv {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (threeCycle a b c)⁻¹ = threeCycle a c b := by
  ext x
  apply (threeCycle a b c).injective
  rw [perm_apply_inv]
  by_cases hxa : x = a
  · rw [hxa, threeCycle_apply_a hac (Ne.symm hbc) hab, threeCycle_apply_c hab hbc hac]
  · by_cases hxb : x = b
    · rw [hxb, threeCycle_apply_c hac (Ne.symm hbc) hab, threeCycle_apply_a hab hbc hac]
    · by_cases hxc : x = c
      · rw [hxc, threeCycle_apply_b hac (Ne.symm hbc) hab, threeCycle_apply_b hab hbc hac]
      · rw [threeCycle_apply_other hxa hxc hxb, threeCycle_apply_other hxa hxb hxc]

lemma threeCycle_rot {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle a b c = threeCycle b c a := by
  ext x
  by_cases hxa : x = a
  · rw [hxa, threeCycle_apply_a hab hbc hac, threeCycle_apply_c hbc (Ne.symm hac) (Ne.symm hab)]
  · by_cases hxb : x = b
    · rw [hxb, threeCycle_apply_b hab hbc hac, threeCycle_apply_a hbc (Ne.symm hac) (Ne.symm hab)]
    · by_cases hxc : x = c
      · rw [hxc, threeCycle_apply_c hab hbc hac, threeCycle_apply_b hbc (Ne.symm hac) (Ne.symm hab)]
      · rw [threeCycle_apply_other hxa hxb hxc, threeCycle_apply_other hxb hxc hxa]

/-- Universal 3-Cycle Lemma: if supp(u) ∩ supp(v) = {x}, then [u, v] = threeCycle x (u x) (v x). -/
lemma commutator_eq_threeCycle {α : Type*} [DecidableEq α]
    (u v : Equiv.Perm α) (x : α)
    (hinter : ∀ y : α, (u y ≠ y ∧ v y ≠ y) ↔ y = x) :
    u * v * u⁻¹ * v⁻¹ = threeCycle x (u x) (v x) ∧
      x ≠ u x ∧ u x ≠ v x ∧ x ≠ v x := by
  have hx_uv : u x ≠ x ∧ v x ≠ x := (hinter x).mpr rfl
  have hux_ne_vx : u x ≠ v x := by
    intro h
    have h1 : u (u x) ≠ u x := fun hu => hx_uv.1 (u.injective hu)
    have h2 : v (v x) ≠ v x := fun hv => hx_uv.2 (v.injective hv)
    rw [← h] at h2
    have h3 : u x = x := (hinter (u x)).mp ⟨h1, h2⟩
    exact hx_uv.1 h3
  have hne : x ≠ u x ∧ u x ≠ v x ∧ x ≠ v x := ⟨Ne.symm hx_uv.1, hux_ne_vx, Ne.symm hx_uv.2⟩
  refine ⟨?_, hne⟩
  have h_u_fix_of_v_move : ∀ y, v y ≠ y → y ≠ x → u y = y := by
    intro y hvy hyx
    by_contra huy
    exact hyx ((hinter y).mp ⟨huy, hvy⟩)
  have h_v_fix_of_u_move : ∀ y, u y ≠ y → y ≠ x → v y = y := by
    intro y huy hyx
    by_contra hvy
    exact hyx ((hinter y).mp ⟨huy, hvy⟩)
  have h_uinv_fix_of_v_move : ∀ y, v y ≠ y → y ≠ x → u⁻¹ y = y := by
    intro y hvy hyx
    apply u.injective
    rw [perm_apply_inv]
    exact (h_u_fix_of_v_move y hvy hyx).symm
  have h_vinv_fix_of_u_move : ∀ y, u y ≠ y → y ≠ x → v⁻¹ y = y := by
    intro y huy hyx
    apply v.injective
    rw [perm_apply_inv]
    exact (h_v_fix_of_u_move y huy hyx).symm
  ext y
  change u (v (u⁻¹ (v⁻¹ y))) = threeCycle x (u x) (v x) y
  by_cases hyx : y = x
  · rw [hyx, threeCycle_apply_a hne.1 hne.2.1 hne.2.2]
    have hvne : v⁻¹ x ≠ x := fun h => hx_uv.2 (by have := congrArg v h; rw [perm_apply_inv] at this; exact this.symm)
    have hvy : v (v⁻¹ x) ≠ v⁻¹ x := by rw [perm_apply_inv]; exact Ne.symm hvne
    rw [h_uinv_fix_of_v_move (v⁻¹ x) hvy hvne, perm_apply_inv]
  · by_cases hyu : y = u x
    · rw [hyu, threeCycle_apply_b hne.1 hne.2.1 hne.2.2]
      have huu : u (u x) ≠ u x := fun h => hx_uv.1 (u.injective h)
      rw [h_vinv_fix_of_u_move (u x) huu hx_uv.1, perm_inv_apply]
      have hvv : v (v x) ≠ v x := fun h => hx_uv.2 (v.injective h)
      exact h_u_fix_of_v_move (v x) hvv hx_uv.2
    · by_cases hyv : y = v x
      · rw [hyv, threeCycle_apply_c hne.1 hne.2.1 hne.2.2, perm_inv_apply]
        have huinv_ne : u⁻¹ x ≠ x := fun h => hx_uv.1 (by have := congrArg u h; rw [perm_apply_inv] at this; exact this.symm)
        have huinv_move : u (u⁻¹ x) ≠ u⁻¹ x := by rw [perm_apply_inv]; exact Ne.symm huinv_ne
        rw [h_v_fix_of_u_move (u⁻¹ x) huinv_move huinv_ne, perm_apply_inv]
      · rw [threeCycle_apply_other hyx hyu hyv]
        by_cases hvy : v y ≠ y
        · have hv_inv_move : v (v⁻¹ y) ≠ v⁻¹ y := by
            rw [perm_apply_inv]
            exact fun h => hvy (by have := congrArg v h.symm; rw [perm_apply_inv] at this; exact this.symm)
          have hv_inv_ne : v⁻¹ y ≠ x := fun h => hyv (by rw [← h, perm_apply_inv])
          rw [h_uinv_fix_of_v_move (v⁻¹ y) hv_inv_move hv_inv_ne, perm_apply_inv,
            h_u_fix_of_v_move y hvy hyx]
        · push Not at hvy
          have hvinv : v⁻¹ y = y := v.injective (by rw [perm_apply_inv, hvy])
          rw [hvinv]
          by_cases huy : u y ≠ y
          · have hu_inv_move : u (u⁻¹ y) ≠ u⁻¹ y := by
              rw [perm_apply_inv]
              exact fun h => huy (by have := congrArg u h.symm; rw [perm_apply_inv] at this; exact this.symm)
            have hu_inv_ne : u⁻¹ y ≠ x := fun h => hyu (by rw [← h, perm_apply_inv])
            rw [h_v_fix_of_u_move (u⁻¹ y) hu_inv_move hu_inv_ne, perm_apply_inv]
          · push Not at huy
            have huinv : u⁻¹ y = y := u.injective (by rw [perm_apply_inv, huy])
            rw [huinv, hvy, huy]

/-- Prime-degree transitivity: any H-invariant equivalence relation on Fin p is equality or universal. -/
lemma prime_degree_eqv_trivial {p : ℕ} (hp : Nat.Prime p) {H : Subgroup (Equiv.Perm (Fin p))}
    (htrans : ∀ x y : Fin p, ∃ g ∈ H, g x = y)
    (R : Fin p → Fin p → Prop) (hR_eqv : Equivalence R)
    (hR_inv : ∀ g ∈ H, ∀ x y, R x y → R (g x) (g y)) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y) := by
  by_cases htriv : ∀ x y, R x y → x = y
  · exact Or.inl htriv
  · right
    push Not at htriv
    obtain ⟨x0, y0, hxy0, hne0⟩ := htriv
    let cls : Fin p → Finset (Fin p) := fun a => Finset.univ.filter (fun b => R a b)
    have hcls_card_eq : ∀ a b : Fin p, (cls a).card = (cls b).card := by
      intro a b
      obtain ⟨g, hg, hgab⟩ := htrans a b
      have himg : (cls a).image g = cls b := by
        ext z
        simp only [Finset.mem_image, cls, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hRaw, rfl⟩
          rw [← hgab]
          exact hR_inv g hg a w hRaw
        · intro hRbz
          refine ⟨g⁻¹ z, ?_, perm_apply_inv g z⟩
          have := hR_inv g⁻¹ (Subgroup.inv_mem H hg) b z hRbz
          rw [← hgab, perm_inv_apply] at this
          exact this
      rw [← himg, Finset.card_image_of_injective _ g.injective]
    have hcls_ge2 : 2 ≤ (cls x0).card := by
      have hx : x0 ∈ cls x0 := by simp [cls, hR_eqv.refl]
      have hy : y0 ∈ cls x0 := by simp [cls, hxy0]
      have hsub : ({x0, y0} : Finset (Fin p)) ⊆ cls x0 := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      calc 2 = ({x0, y0} : Finset (Fin p)).card := (Finset.card_pair hne0).symm
        _ ≤ (cls x0).card := Finset.card_le_card hsub
    let S_cls : Finset (Finset (Fin p)) := Finset.univ.image cls
    have hdisj : Set.PairwiseDisjoint (S_cls : Set (Finset (Fin p))) id := by
      intro C1 hC1 C2 hC2 hne
      rw [Finset.mem_coe, Finset.mem_image] at hC1 hC2
      rcases hC1 with ⟨a1, _, rfl⟩
      rcases hC2 with ⟨a2, _, rfl⟩
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      have hRa1a2 : R a1 a2 := hR_eqv.trans hz1 (hR_eqv.symm hz2)
      apply hne
      ext w
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hR_eqv.trans (hR_eqv.symm hRa1a2) h, fun h => hR_eqv.trans hRa1a2 h⟩
    have hunion : S_cls.biUnion id = Finset.univ := by
      ext z
      simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
      exact ⟨cls z, Finset.mem_image_of_mem cls (Finset.mem_univ z),
        by simp [cls, hR_eqv.refl]⟩
    have hp_eq : p = S_cls.card * (cls x0).card := by
      calc p = (Finset.univ : Finset (Fin p)).card := (Fintype.card_fin p).symm
        _ = (S_cls.biUnion id).card := by rw [hunion]
        _ = ∑ C ∈ S_cls, C.card := Finset.card_biUnion hdisj
        _ = ∑ _C ∈ S_cls, (cls x0).card := by
            apply Finset.sum_congr rfl
            intro C hC
            rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
            exact hcls_card_eq a x0
        _ = S_cls.card * (cls x0).card := by rw [Finset.sum_const, smul_eq_mul]
    have hdvd : (cls x0).card ∣ p := ⟨S_cls.card, by linarith⟩
    have hcard_p : (cls x0).card = p := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · omega
      · exact hp'
    intro a b
    have hcls_univ : cls a = Finset.univ :=
      Finset.eq_univ_of_card (cls a) (by rw [hcls_card_eq a x0, hcard_p, Fintype.card_fin])
    have hb : b ∈ cls a := by rw [hcls_univ]; exact Finset.mem_univ b
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb

/-- Separation lemma: for prime-degree transitive H and proper nonempty F, any distinct x, y can be separated. -/
lemma exists_sep_of_prime_trans {p : ℕ} (hp : Nat.Prime p) {H : Subgroup (Equiv.Perm (Fin p))}
    (htrans : ∀ x y : Fin p, ∃ g ∈ H, g x = y)
    (F : Fin p → Prop) (a0 b0 : Fin p) (ha0 : F a0) (hb0 : ¬ F b0)
    (x y : Fin p) (hxy : x ≠ y) :
    ∃ h0 ∈ H, F (h0 x) ∧ ¬ F (h0 y) := by
  by_contra hno
  push Not at hno
  have hiff : ∀ h0 ∈ H, F (h0 x) ↔ F (h0 y) := by
    let Hset : Finset (Equiv.Perm (Fin p)) := Finset.univ.filter (fun g => g ∈ H)
    let Ax := Hset.filter (fun g => F (g x))
    let Ay := Hset.filter (fun g => F (g y))
    have hsub : Ax ⊆ Ay := by
      intro g hg
      simp only [Ax, Ay, Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨hg.1, hno g hg.1 hg.2⟩
    obtain ⟨t, ht, htxy⟩ := htrans x y
    have hcard_eq : Ax.card = Ay.card := by
      have himg : Ay.image (fun g => g * t) = Ax := by
        ext g
        simp only [Finset.mem_image, Ax, Ay, Hset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨g', ⟨hg', hFg'⟩, rfl⟩
          exact ⟨Subgroup.mul_mem H hg' ht, by rw [Equiv.Perm.mul_apply, htxy]; exact hFg'⟩
        · rintro ⟨hg, hFg⟩
          refine ⟨g * t⁻¹, ⟨Subgroup.mul_mem H hg (Subgroup.inv_mem H ht), ?_⟩, by group⟩
          rw [Equiv.Perm.mul_apply, ← htxy, perm_inv_apply]
          exact hFg
      rw [← himg, Finset.card_image_of_injective _ (fun g1 g2 h => mul_right_cancel h)]
    have heq : Ax = Ay := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro h0 hh0
    have h1 : h0 ∈ Ax ↔ h0 ∈ Ay := by rw [heq]
    simp only [Ax, Ay, Hset, Finset.mem_filter, Finset.mem_univ, true_and, hh0] at h1
    exact h1
  let R : Fin p → Fin p → Prop := fun u v => ∀ h0 ∈ H, F (h0 u) ↔ F (h0 v)
  have hR_eqv : Equivalence R :=
    ⟨fun _ _ _ => Iff.rfl, fun h h0 hh0 => (h h0 hh0).symm,
     fun h1 h2 h0 hh0 => (h1 h0 hh0).trans (h2 h0 hh0)⟩
  have hR_inv : ∀ g ∈ H, ∀ u v, R u v → R (g u) (g v) := by
    intro g hg u v huv h0 hh0
    have := huv (h0 * g) (Subgroup.mul_mem H hh0 hg)
    simpa [Equiv.Perm.mul_apply] using this
  rcases prime_degree_eqv_trivial hp htrans R hR_eqv hR_inv with htriv | huniv
  · exact hxy (htriv x y hiff)
  · have := huniv a0 b0 1 (Subgroup.one_mem H)
    simp only [Equiv.Perm.one_apply] at this
    exact hb0 (this.mp ha0)

/-- Existence of a 3-cycle in tripleSubgroup p (p - d) k. -/
lemma tripleSubgroup_exists_threeCycle {p d k : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p)
    (hp_big : 10 * k ^ 5 + 100 < p) (hd1 : 1 ≤ d) (hdk : d ≤ k + 1)
    (hcop : Nat.Coprime (p - k) d) :
    ∃ a b c : Fin p, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      threeCycle a b c ∈ tripleSubgroup p (p - d) k (by omega)
        (by have : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k; omega) := by
  have hk5 : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k
  have hk_le_big : k + d < p := by omega
  have hdp : d < p := by omega
  let H := tripleSubgroup p (p - d) k (by omega) (by omega)
  let σ := sigmaPerm p d hdp
  have hσ_mem : σ ∈ H := by
    have h := sigmaPerm_mem (p := p) (m := p - d) (k := k) (by omega) (by omega)
    have hsub : d = p - (p - d) := by omega
    convert h using 2
  let u := pRev p k (by omega)
  have hu_mem : u ∈ H := Subgroup.subset_closure (by simp [u])
  let S : Finset (Fin p) := Finset.univ.filter (fun x => u x ≠ x)
  have h0_mem : (⟨0, by omega⟩ : Fin p) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have hv := congrArg Fin.val h
    have hlt0 : (⟨0, by omega⟩ : Fin p).val < k := by dsimp; omega
    rw [pRev_apply_lt (by omega) ⟨0, by omega⟩ hlt0] at hv
    dsimp at hv; omega
  have hkm1_mem : (⟨k - 1, by omega⟩ : Fin p) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have hv := congrArg Fin.val h
    have hltk : (⟨k - 1, by omega⟩ : Fin p).val < k := by dsimp; omega
    rw [pRev_apply_lt (by omega) ⟨k - 1, by omega⟩ hltk] at hv
    dsimp at hv; omega
  have hS_sub_k : ∀ x ∈ S, x.val < k := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hge
    exact hx (pRev_apply_ge (by omega) x (by omega))
  have hS_card_le : S.card ≤ k := by
    have hsub : S.image Fin.val ⊆ Finset.range k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact Finset.mem_range.mpr (hS_sub_k y hy)
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub
      _ = k := Finset.card_range k
  have hthree_of_one : ∀ g ∈ H, (S ∩ S.image g).card = 1 →
      ∃ a b c : Fin p, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ threeCycle a b c ∈ H := by
    intro g hg hcard1
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
    let v := g * u * g⁻¹
    have hv_mem : v ∈ H := Subgroup.mul_mem H (Subgroup.mul_mem H hg hu_mem) (Subgroup.inv_mem H hg)
    have hinter : ∀ y : Fin p, (u y ≠ y ∧ v y ≠ y) ↔ y = x := by
      intro y
      have hv_iff : v y ≠ y ↔ y ∈ S.image g := by
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, v]
        constructor
        · intro hvy
          refine ⟨g⁻¹ y, ?_, perm_apply_inv g y⟩
          intro hu_fix
          apply hvy
          change g (u (g⁻¹ y)) = y
          rw [hu_fix, perm_apply_inv]
        · rintro ⟨z, huz, rfl⟩ hvg
          apply huz
          change g (u (g⁻¹ (g z))) = g z at hvg
          rw [perm_inv_apply] at hvg
          exact g.injective hvg
      have hu_iff : u y ≠ y ↔ y ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hu_iff, hv_iff, ← Finset.mem_inter, hx_eq, Finset.mem_singleton]
    have ⟨hcomm, hne1, hne2, hne3⟩ := commutator_eq_threeCycle u v x hinter
    refine ⟨x, u x, v x, hne1, hne2, hne3, ?_⟩
    rw [← hcomm]
    exact Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.mul_mem H hu_mem hv_mem)
      (Subgroup.inv_mem H hu_mem)) (Subgroup.inv_mem H hv_mem)
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    apply hthree_of_one (σ ^ (k - 1)) (Subgroup.pow_mem H hσ_mem _)
    have hEq : S ∩ S.image (σ ^ (k - 1)) = {⟨k - 1, by omega⟩} := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨hyS, z, hzS, rfl⟩
        have hzk : z.val < k := hS_sub_k z hzS
        have hyk : ((σ ^ (k - 1)) z).val < k := hS_sub_k _ hyS
        have hlt : z.val + (k - 1) * 1 < p := by omega
        have hval : ((σ ^ (k - 1)) z).val = z.val + (k - 1) * 1 :=
          sigmaPerm_pow_add hdp (k - 1) z hlt
        apply Fin.ext
        dsimp
        omega
      · rintro rfl
        refine ⟨hkm1_mem, ⟨0, by omega⟩, h0_mem, ?_⟩
        apply Fin.ext
        have hlt : (0 : ℕ) + (k - 1) * 1 < p := by omega
        have hval : ((σ ^ (k - 1)) ⟨0, by omega⟩).val = 0 + (k - 1) * 1 :=
          sigmaPerm_pow_add hdp (k - 1) ⟨0, by omega⟩ hlt
        simpa using hval
    rw [hEq, Finset.card_singleton]
  · have hd2 : 2 ≤ d := by omega
    have hr_pos : 1 ≤ p % d := by
      by_contra h0
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hp'
      · omega
      · omega
    have hr_lt : p % d < d := Nat.mod_lt p (by omega)
    let F : Fin p → Prop := fun x => x.val % d < p % d
    have ha0 : F ⟨0, by omega⟩ := by dsimp [F]; omega
    have hb0 : ¬ F ⟨p % d, lt_trans hr_lt hdp⟩ := by
      dsimp [F]; rw [Nat.mod_eq_of_lt hr_lt]; omega
    have htrans := tripleSubgroup_transitive hk hd1 hdk hk_le_big hcop
    have hex : ∃ m : ℕ, 0 < m ∧ ∃ g ∈ H, (S ∩ S.image g).card = m := by
      refine ⟨S.card, Finset.card_pos.mpr ⟨_, h0_mem⟩, 1, Subgroup.one_mem H, ?_⟩
      simp
    let m := Nat.find hex
    obtain ⟨hm_pos, g, hg_mem, hg_card⟩ := Nat.find_spec hex
    by_cases hm1 : m = 1
    · exact hthree_of_one g hg_mem (hg_card.trans hm1)
    · exfalso
      have hm2 : 2 ≤ m := by omega
      have hcard_ge2 : 1 < (S ∩ S.image g).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard_ge2
      obtain ⟨h0, hh0_mem, hFx, hFy⟩ :=
        exists_sep_of_prime_trans hp htrans F ⟨0, by omega⟩ ⟨p % d, lt_trans hr_lt hdp⟩ ha0 hb0 x y hxy
      let S1 := S.image h0
      let S2 := S.image (h0 * g)
      have hS1_card : S1.card ≤ k := by rw [Finset.card_image_of_injective _ h0.injective]; exact hS_card_le
      have hS2_card : S2.card ≤ k := by rw [Finset.card_image_of_injective _ (h0 * g).injective]; exact hS_card_le
      let τ := σ ^ (2 * (p / d + 1))
      have hτ_mem : τ ∈ H := Subgroup.pow_mem H hσ_mem _
      have hτ_F : ∀ z : Fin p, F z → τ z = z := fun z hz => sigmaPerm_pow_two_q_add_one_F hd1 hdp z hz
      have hτ_M : ∀ z : Fin p, ¬ F z → τ z = (σ ^ 2) z := by
        intro z hz
        have hM : p % d ≤ z.val % d := by dsimp [F] at hz; omega
        have h2 : 2 * (p / d + 1) = 2 + 2 * (p / d) := by omega
        dsimp [τ]
        rw [h2, pow_add, Equiv.Perm.mul_apply, sigmaPerm_pow_two_q_M hd1 hdp z hM]
      have hτ_pow_M : ∀ (L : ℕ) (z : Fin p), ¬ F z → (τ ^ L) z = (σ ^ (2 * L)) z := by
        intro L
        induction L with
        | zero => intro z _; simp
        | succ L ih =>
          intro z hz
          have hM : p % d ≤ z.val % d := by dsimp [F] at hz; omega
          rw [pow_succ', Equiv.Perm.mul_apply, ih z hz]
          have hM2 : ¬ F ((σ ^ (2 * L)) z) := by
            dsimp [F]; push Not
            exact sigmaPerm_pow_preserves_M hd1 hdp (2 * L) z hM
          rw [hτ_M _ hM2, ← Equiv.Perm.mul_apply, ← pow_add]
          congr 1; ring
      have hq_big : 2 * (k ^ 2 + 1) < p / d := by
        have h1 : (2 * (k ^ 2 + 1) + 1) * d ≤ 10 * k ^ 5 + 100 := by
          have : (2 * (k ^ 2 + 1) + 1) * (k + 1) ≤ 10 * k ^ 5 + 100 := by
            have hk3 : k ^ 3 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
            have hk2' : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            nlinarith
          nlinarith
        have h2 : (2 * (k ^ 2 + 1) + 1) * d ≤ p := by omega
        have := Nat.div_le_div_right (c := d) h2
        rw [Nat.mul_div_cancel _ (by omega)] at this
        omega
      let I := Finset.Icc 1 (k ^ 2 + 1)
      let bad (z w : Fin p) : Finset ℕ := I.filter (fun L => (τ ^ L) z = w)
      have hbad_le1 : ∀ z : Fin p, ¬ F z → ∀ w : Fin p, (bad z w).card ≤ 1 := by
        intro z hz w
        rw [Finset.card_le_one]
        intro L1 hL1 L2 hL2
        simp only [bad, I, Finset.mem_filter, Finset.mem_Icc] at hL1 hL2
        by_contra hne
        wlog hlt : L1 < L2 generalizing L1 L2
        · exact this L2 L1 hL2 hL1 (Ne.symm hne) (by omega)
        have heq : (τ ^ L1) z = (τ ^ L2) z := hL1.2.trans hL2.2.symm
        rw [hτ_pow_M L1 z hz, hτ_pow_M L2 z hz] at heq
        have hdiff : 2 * L2 = 2 * (L2 - L1) + 2 * L1 := by omega
        rw [hdiff, pow_add, Equiv.Perm.mul_apply] at heq
        have hM_img : p % d ≤ ((σ ^ (2 * L1)) z).val % d := by
          have hM : p % d ≤ z.val % d := by dsimp [F] at hz; omega
          exact sigmaPerm_pow_preserves_M hd1 hdp (2 * L1) z hM
        exact sigmaPerm_pow_ne_self_M hd1 hdp ((σ ^ (2 * L1)) z) hM_img (2 * (L2 - L1))
          (by omega) (by omega) heq.symm
      let badAll : Finset ℕ := (S2.filter (fun z => ¬ F z) ×ˢ S1).biUnion (fun p0 => bad p0.1 p0.2)
      have hbadAll_card : badAll.card ≤ k ^ 2 := by
        calc badAll.card ≤ ∑ p0 ∈ S2.filter (fun z => ¬ F z) ×ˢ S1, (bad p0.1 p0.2).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _p0 ∈ S2.filter (fun z => ¬ F z) ×ˢ S1, 1 := by
              apply Finset.sum_le_sum
              intro p0 hp0
              rw [Finset.mem_product, Finset.mem_filter] at hp0
              exact hbad_le1 p0.1 hp0.1.2 p0.2
          _ = (S2.filter (fun z => ¬ F z) ×ˢ S1).card := by simp
          _ = (S2.filter (fun z => ¬ F z)).card * S1.card := Finset.card_product _ _
          _ ≤ S2.card * S1.card := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
          _ ≤ k * k := Nat.mul_le_mul hS2_card hS1_card
          _ = k ^ 2 := by ring
      have hI_card : I.card = k ^ 2 + 1 := by simp [I]
      have hgood_nonempty : (I \ badAll).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : I ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨L, hL⟩ := hgood_nonempty
      rw [Finset.mem_sdiff] at hL
      have hL_disj : ∀ z ∈ S2, ¬ F z → (τ ^ L) z ∉ S1 := by
        intro z hzS2 hzM hmem
        apply hL.2
        rw [Finset.mem_biUnion]
        refine ⟨(z, (τ ^ L) z), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_filter]
          exact ⟨⟨hzS2, hzM⟩, hmem⟩
        · simp [bad, hL.1]
      let A := τ ^ L
      have hA_mem : A ∈ H := Subgroup.pow_mem H hτ_mem L
      have hτ_pow_F : ∀ (n : ℕ) (z : Fin p), F z → (τ ^ n) z = z := by
        intro n
        induction n with
        | zero => intro z _; simp
        | succ n ih => intro z hz; rw [pow_succ', Equiv.Perm.mul_apply, ih z hz, hτ_F z hz]
      have hA_F : ∀ z : Fin p, F z → A z = z := fun z hz => hτ_pow_F L z hz
      let g' := h0⁻¹ * A * h0 * g
      have hg'_mem : g' ∈ H :=
        Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.inv_mem H hh0_mem) hA_mem) hh0_mem) hg_mem
      have hS_inter_eq : (S ∩ S.image g').card = (S1 ∩ S2.image A).card := by
        have himg : (S ∩ S.image g').image h0 = S1 ∩ S2.image A := by
          ext z
          simp only [Finset.mem_image, Finset.mem_inter, S1, S2]
          constructor
          · rintro ⟨w, ⟨hwS, w', hw'S, rfl⟩, rfl⟩
            refine ⟨⟨g' w', hwS, rfl⟩, (h0 * g) w', ⟨w', hw'S, rfl⟩, ?_⟩
            simp [g', Equiv.Perm.mul_apply]
          · rintro ⟨⟨w1, hw1S, rfl⟩, z2, ⟨w2, hw2S, rfl⟩, hAz2⟩
            refine ⟨w1, ⟨hw1S, w2, hw2S, ?_⟩, rfl⟩
            apply h0.injective
            simpa [g', Equiv.Perm.mul_apply] using hAz2
        rw [← himg, Finset.card_image_of_injective _ h0.injective]
      have hS1_S2A : S1 ∩ S2.image A = (S1 ∩ S2).filter F := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨hz1, w, hw2, rfl⟩
          by_cases hFw : F w
          · rw [hA_F w hFw] at hz1 ⊢
            exact ⟨⟨hz1, hw2⟩, hFw⟩
          · exact absurd hz1 (hL_disj w hw2 hFw)
        · rintro ⟨⟨hz1, hz2⟩, hFz⟩
          exact ⟨hz1, z, hz2, hA_F z hFz⟩
      have hS1_S2_card : (S1 ∩ S2).card = m := by
        have himg : (S ∩ S.image g).image h0 = S1 ∩ S2 := by
          ext z
          simp only [Finset.mem_image, Finset.mem_inter, S1, S2]
          constructor
          · rintro ⟨w, ⟨hwS, w', hw'S, rfl⟩, rfl⟩
            exact ⟨⟨g w', hwS, rfl⟩, w', hw'S, rfl⟩
          · rintro ⟨⟨w1, hw1S, rfl⟩, w2, hw2S, h2⟩
            refine ⟨w1, ⟨hw1S, w2, hw2S, h0.injective h2⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ h0.injective, hg_card]
      have hpos' : 0 < (S ∩ S.image g').card := by
        rw [hS_inter_eq, hS1_S2A]
        refine Finset.card_pos.mpr ⟨h0 x, ?_⟩
        rw [Finset.mem_filter, Finset.mem_inter]
        rw [Finset.mem_inter, Finset.mem_image] at hx
        rcases hx with ⟨hxS, x', hx'S, hx'eq⟩
        exact ⟨⟨Finset.mem_image_of_mem h0 hxS,
          Finset.mem_image.mpr ⟨x', hx'S, by simp [Equiv.Perm.mul_apply, hx'eq]⟩⟩, hFx⟩
      have hlt' : (S ∩ S.image g').card < m := by
        rw [hS_inter_eq, hS1_S2A, ← hS1_S2_card]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨h0 y, ?_, ?_⟩
        · rw [Finset.mem_inter]
          rw [Finset.mem_inter, Finset.mem_image] at hy
          rcases hy with ⟨hyS, y', hy'S, hy'eq⟩
          exact ⟨Finset.mem_image_of_mem h0 hyS,
            Finset.mem_image.mpr ⟨y', hy'S, by simp [Equiv.Perm.mul_apply, hy'eq]⟩⟩
        · rw [Finset.mem_filter]; exact fun h => hFy h.2
      have hmin := Nat.find_min hex hlt'
      exact hmin ⟨hpos', g', hg'_mem, rfl⟩

/-! Part 2.4: Prime-degree transitivity + 3-cycle + odd r_p => H = ⊤ -/

lemma all_threeCycles_of_prime_trans {p : ℕ} (hp : Nat.Prime p) {H : Subgroup (Equiv.Perm (Fin p))}
    (htrans : ∀ x y : Fin p, ∃ g ∈ H, g x = y)
    (a0 b0 c0 : Fin p) (hab0 : a0 ≠ b0) (hbc0 : b0 ≠ c0) (hac0 : a0 ≠ c0)
    (h3 : threeCycle a0 b0 c0 ∈ H) :
    ∀ a b c : Fin p, a ≠ b → b ≠ c → a ≠ c → threeCycle a b c ∈ H := by
  let S3 : Set (Equiv.Perm (Fin p)) :=
    {g | g ∈ H ∧ ∃ a b c : Fin p, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ g = threeCycle a b c}
  let N : Subgroup (Equiv.Perm (Fin p)) := Subgroup.closure S3
  have hN_le : N ≤ H := by
    rw [Subgroup.closure_le]
    intro _ hg
    exact hg.1
  have hN_conj : ∀ h ∈ H, ∀ g ∈ N, h * g * h⁻¹ ∈ N := by
    intro h hh g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      apply Subgroup.subset_closure
      rcases hx with ⟨hxH, a, b, c, hab, hbc, hac, rfl⟩
      refine ⟨Subgroup.mul_mem H (Subgroup.mul_mem H hh hxH) (Subgroup.inv_mem H hh),
        h a, h b, h c, fun e => hab (h.injective e), fun e => hbc (h.injective e),
        fun e => hac (h.injective e), threeCycle_conj h a b c⟩
    | one => simp
    | mul x y _ _ ihx ihy =>
      have : h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem N ihx ihy
    | inv x _ ihx =>
      have : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
      rw [this]; exact Subgroup.inv_mem N ihx
  have hN_trans : ∀ x y : Fin p, ∃ g ∈ N, g x = y := by
    let R : Fin p → Fin p → Prop := fun x y => ∃ g ∈ N, g x = y
    have hR_eqv : Equivalence R :=
      ⟨fun x => ⟨1, Subgroup.one_mem N, rfl⟩,
       fun ⟨g, hg, hgx⟩ => ⟨g⁻¹, Subgroup.inv_mem N hg, by rw [← hgx, perm_inv_apply]⟩,
       fun ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩ => ⟨g2 * g1, Subgroup.mul_mem N hg2 hg1, by rw [Equiv.Perm.mul_apply, h1, h2]⟩⟩
    have hR_inv : ∀ h ∈ H, ∀ x y, R x y → R (h x) (h y) := by
      rintro h hh x y ⟨g, hg, hgx⟩
      refine ⟨h * g * h⁻¹, hN_conj h hh g hg, ?_⟩
      simp [Equiv.Perm.mul_apply, hgx]
    rcases prime_degree_eqv_trivial hp htrans R hR_eqv hR_inv with htriv | huniv
    · exfalso
      have hmem : threeCycle a0 b0 c0 ∈ N := Subgroup.subset_closure ⟨h3, a0, b0, c0, hab0, hbc0, hac0, rfl⟩
      exact hab0 (htriv a0 b0 ⟨threeCycle a0 b0 c0, hmem, threeCycle_apply_a hab0 hbc0 hac0⟩)
    · exact huniv
  let hasAll3 (C : Finset (Fin p)) : Prop :=
    ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → b ≠ c → a ≠ c → threeCycle a b c ∈ N
  have hex_C : ∃ C : Finset (Fin p), hasAll3 C ∧ 3 ≤ C.card := by
    refine ⟨{a0, b0, c0}, ?_, ?_⟩
    · intro a ha b hb c hc hab hbc hac
      have hmem : threeCycle a0 b0 c0 ∈ N := Subgroup.subset_closure ⟨h3, a0, b0, c0, hab0, hbc0, hac0, rfl⟩
      have hinv : threeCycle a0 c0 b0 ∈ N := by
        rw [← threeCycle_inv hab0 hbc0 hac0]; exact Subgroup.inv_mem N hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact absurd rfl hbc
        | exact absurd rfl hac
        | exact hmem
        | exact hinv
        | (rw [← threeCycle_rot hab0 hbc0 hac0]; exact hmem)
        | (rw [← threeCycle_rot hbc0 (Ne.symm hac0) (Ne.symm hab0), ← threeCycle_rot hab0 hbc0 hac0]; exact hmem)
        | (rw [← threeCycle_rot hac0 (Ne.symm hbc0) hab0]; exact hinv)
        | (rw [← threeCycle_rot (Ne.symm hbc0) (Ne.symm hab0) (Ne.symm hac0), ← threeCycle_rot hac0 (Ne.symm hbc0) hab0]; exact hinv)
    · rw [Finset.card_insert_of_notMem (by simp [hab0, hac0]),
        Finset.card_insert_of_notMem (by simp [hbc0]), Finset.card_singleton]
  let validCs : Finset (Finset (Fin p)) := Finset.univ.filter (fun C => hasAll3 C ∧ 3 ≤ C.card)
  have hvalid_ne : validCs.Nonempty := by
    rcases hex_C with ⟨C, hC⟩
    exact ⟨C, by simp [validCs, hC]⟩
  obtain ⟨C, hC_mem, hC_max⟩ := validCs.exists_max_image Finset.card hvalid_ne
  simp only [validCs, Finset.mem_filter, Finset.mem_univ, true_and] at hC_mem
  rcases hC_mem with ⟨hC_all3, hC_ge3⟩
  have hextend : ∀ x ∈ C, ∀ y ∈ C, ∀ w ∉ C, x ≠ y → threeCycle x y w ∈ N → False := by
    intro x hxC y hyC w hwC hxy hxyw
    have hflip : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → threeCycle u v w ∈ N → threeCycle v u w ∈ N := by
      intro u huC v hvC huv huvw
      have hwu : w ≠ u := fun h => hwC (h ▸ huC)
      have hwv : w ≠ v := fun h => hwC (h ▸ hvC)
      have h1 : (threeCycle u v w)⁻¹ = threeCycle u w v :=
        threeCycle_inv huv (Ne.symm hwv) (Ne.symm hwu)
      have h2 : threeCycle u w v = threeCycle v u w :=
        (threeCycle_rot (Ne.symm hwu) hwv huv).trans (threeCycle_rot hwv (Ne.symm huv) hwu)
      rw [← h2, ← h1]
      exact Subgroup.inv_mem N huvw
    have hstep1 : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → threeCycle u v w ∈ N →
        ∀ v' ∈ C, v' ≠ u → threeCycle u v' w ∈ N := by
      intro u huC v hvC huv huvw v' hv'C hv'u
      by_cases hv'v : v' = v
      · rw [hv'v]; exact huvw
      · have h3_C : threeCycle v u v' ∈ N :=
          hC_all3 v hvC u huC v' hv'C (Ne.symm huv) (Ne.symm hv'u) (Ne.symm hv'v)
        have hinv_w : threeCycle v u w ∈ N := hflip u huC v hvC huv huvw
        have hconj := Subgroup.mul_mem N (Subgroup.mul_mem N h3_C hinv_w) (Subgroup.inv_mem N h3_C)
        rw [threeCycle_conj] at hconj
        have hw_ne_v : w ≠ v := fun h => hwC (h ▸ hvC)
        have hw_ne_u : w ≠ u := fun h => hwC (h ▸ huC)
        have hw_ne_v' : w ≠ v' := fun h => hwC (h ▸ hv'C)
        rw [threeCycle_apply_a (Ne.symm huv) (Ne.symm hv'u) (Ne.symm hv'v),
          threeCycle_apply_b (Ne.symm huv) (Ne.symm hv'u) (Ne.symm hv'v),
          threeCycle_apply_other hw_ne_v hw_ne_u hw_ne_v'] at hconj
        exact hconj
    have hall_pair : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → threeCycle a b w ∈ N := by
      intro a haC b hbC hab
      have hxb : ∀ b' ∈ C, b' ≠ x → threeCycle x b' w ∈ N := fun b' hb' hne =>
        hstep1 x hxC y hyC hxy hxyw b' hb' hne
      by_cases hax : a = x
      · rw [hax]; exact hxb b hbC (Ne.symm (hax ▸ hab))
      · by_cases hbx : b = x
        · rw [hbx]; exact hflip x hxC a haC (Ne.symm hax) (hxb a haC hax)
        · have h1 : threeCycle x b w ∈ N := hxb b hbC hbx
          have h2 : threeCycle b x w ∈ N := hflip x hxC b hbC (Ne.symm hbx) h1
          have h3' : threeCycle b a w ∈ N := hstep1 b hbC x hxC hbx h2 a haC hab
          exact hflip b hbC a haC (Ne.symm hab) h3'
    have hC'_all3 : hasAll3 (insert w C) := by
      intro a ha b hb c hc hab hbc hac
      simp only [Finset.mem_insert] at ha hb hc
      rcases ha with rfl | haC
      · rcases hb with rfl | hbC
        · exact absurd rfl hab
        · rcases hc with rfl | hcC
          · exact absurd rfl hac
          · rw [threeCycle_rot hab hbc hac]; exact hall_pair b hbC c hcC hbc
      · rcases hb with rfl | hbC
        · rcases hc with rfl | hcC
          · exact absurd rfl hbc
          · rw [threeCycle_rot hab hbc hac, threeCycle_rot hbc (Ne.symm hac) (Ne.symm hab)]
            exact hall_pair c hcC a haC (Ne.symm hac)
        · rcases hc with rfl | hcC
          · exact hall_pair a haC b hbC hab
          · exact hC_all3 a haC b hbC c hcC hab hbc hac
    have hC'_mem : insert w C ∈ validCs := by
      simp only [validCs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hC'_all3, le_trans hC_ge3 (Finset.card_le_card (Finset.subset_insert w C))⟩
    have hle := hC_max (insert w C) hC'_mem
    rw [Finset.card_insert_of_notMem hwC] at hle
    omega
  have hC_univ : C = Finset.univ := by
    by_contra hne
    have hex_not : ∃ z : Fin p, z ∉ C := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨z0, hz0⟩ := hex_not
    have hex_in : ∃ x : Fin p, x ∈ C := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0⟩ := hex_in
    have hex_gen : ∃ γ ∈ S3, ∃ u ∈ C, γ u ∉ C := by
      by_contra hall; push Not at hall
      have hpres : ∀ g ∈ N, ∀ u ∈ C, g u ∈ C := by
        intro g hg
        have hS3_iff : ∀ γ ∈ S3, ∀ u, u ∈ C ↔ γ u ∈ C := by
          intro γ hγ
          have hsub : C.image γ ⊆ C := by
            intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hall γ hγ u hu
          have heq : C.image γ = C :=
            Finset.eq_of_subset_of_card_le hsub (le_of_eq (Finset.card_image_of_injective C γ.injective).symm)
          intro u
          constructor
          · intro hu; exact hall γ hγ u hu
          · intro hγu
            rw [← heq, Finset.mem_image] at hγu
            rcases hγu with ⟨u', hu', hu'eq⟩
            exact (γ.injective hu'eq) ▸ hu'
        intro u hu
        exact (closure_preserves_pred_iff (fun z => z ∈ C) hS3_iff g hg u).mp hu
      obtain ⟨g, hg, hgx0⟩ := hN_trans x0 z0
      exact hz0 (hgx0 ▸ hpres g hg x0 hx0)
    obtain ⟨γ, hγS3, u0, hu0C, hγu0⟩ := hex_gen
    have hγN : γ ∈ N := Subgroup.subset_closure hγS3
    rcases hγS3 with ⟨_, x, y, z, hxy, hyz, hxz, rfl⟩
    have hnot_all_in : ¬ (x ∈ C ∧ y ∈ C ∧ z ∈ C) := by
      rintro ⟨hxC, hyC, hzC⟩
      by_cases h1 : u0 = x
      · rw [h1, threeCycle_apply_a hxy hyz hxz] at hγu0; exact hγu0 hyC
      · by_cases h2 : u0 = y
        · rw [h2, threeCycle_apply_b hxy hyz hxz] at hγu0; exact hγu0 hzC
        · by_cases h3' : u0 = z
          · rw [h3', threeCycle_apply_c hxy hyz hxz] at hγu0; exact hγu0 hxC
          · rw [threeCycle_apply_other h1 h2 h3'] at hγu0; exact hγu0 hu0C
    have hnot_all_out : ¬ (x ∉ C ∧ y ∉ C ∧ z ∉ C) := by
      rintro ⟨hxC, hyC, hzC⟩
      have h1 : u0 ≠ x := fun h => hxC (h ▸ hu0C)
      have h2 : u0 ≠ y := fun h => hyC (h ▸ hu0C)
      have h3' : u0 ≠ z := fun h => hzC (h ▸ hu0C)
      rw [threeCycle_apply_other h1 h2 h3'] at hγu0
      exact hγu0 hu0C
    have h1_in_C : ∀ a b c : Fin p, a ≠ b → b ≠ c → a ≠ c →
        threeCycle a b c ∈ N → a ∈ C → b ∉ C → c ∉ C → False := by
      intro a b c hab hbc hac habc haC hbC hcC
      have hcard_er : 2 ≤ (C.erase a).card := by rw [Finset.card_erase_of_mem haC]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (C.erase a).card)
      rw [Finset.mem_erase] at hu hv
      have hδN : threeCycle a u v ∈ N := hC_all3 a haC u hu.2 v hv.2 (Ne.symm hu.1) huv (Ne.symm hv.1)
      have hinter : ∀ t : Fin p, (threeCycle a u v t ≠ t ∧ threeCycle a b c t ≠ t) ↔ t = a := by
        intro t
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hta
          by_cases htu : t = u
          · rw [htu] at h2
            have hub : u ≠ b := fun h => hbC (h ▸ hu.2)
            have huc : u ≠ c := fun h => hcC (h ▸ hu.2)
            exact h2 (threeCycle_apply_other hu.1 hub huc)
          · by_cases htv : t = v
            · rw [htv] at h2
              have hvb : v ≠ b := fun h => hbC (h ▸ hv.2)
              have hvc : v ≠ c := fun h => hcC (h ▸ hv.2)
              exact h2 (threeCycle_apply_other hv.1 hvb hvc)
            · exact h1 (threeCycle_apply_other hta htu htv)
        · rintro rfl
          rw [threeCycle_apply_a (Ne.symm hu.1) huv (Ne.symm hv.1), threeCycle_apply_a hab hbc hac]
          exact ⟨hu.1, Ne.symm hab⟩
      have ⟨hcomm, _, _, _⟩ := commutator_eq_threeCycle (threeCycle a u v) (threeCycle a b c) a hinter
      rw [threeCycle_apply_a (Ne.symm hu.1) huv (Ne.symm hv.1), threeCycle_apply_a hab hbc hac] at hcomm
      have hcommN : threeCycle a u b ∈ N := by
        rw [← hcomm]
        exact Subgroup.mul_mem N (Subgroup.mul_mem N (Subgroup.mul_mem N hδN habc)
          (Subgroup.inv_mem N hδN)) (Subgroup.inv_mem N habc)
      exact hextend a haC u hu.2 b hbC (Ne.symm hu.1) hcommN
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C <;> by_cases hzC : z ∈ C
    · exact hnot_all_in ⟨hxC, hyC, hzC⟩
    · exact hextend x hxC y hyC z hzC hxy hγN
    · have hrot : threeCycle z x y ∈ N := by
        rw [← threeCycle_rot hyz (Ne.symm hxz) (Ne.symm hxy), ← threeCycle_rot hxy hyz hxz]; exact hγN
      exact hextend z hzC x hxC y hyC (Ne.symm hxz) hrot
    · exact h1_in_C x y z hxy hyz hxz hγN hxC hyC hzC
    · have hrot : threeCycle y z x ∈ N := by rw [← threeCycle_rot hxy hyz hxz]; exact hγN
      exact hextend y hyC z hzC x hxC hyz hrot
    · have hrot : threeCycle y z x ∈ N := by rw [← threeCycle_rot hxy hyz hxz]; exact hγN
      exact h1_in_C y z x hyz (Ne.symm hxz) (Ne.symm hxy) hrot hyC hzC hxC
    · have hrot : threeCycle z x y ∈ N := by
        rw [← threeCycle_rot hyz (Ne.symm hxz) (Ne.symm hxy), ← threeCycle_rot hxy hyz hxz]; exact hγN
      exact h1_in_C z x y (Ne.symm hxz) hxy (Ne.symm hyz) hrot hzC hxC hyC
    · exact hnot_all_out ⟨hxC, hyC, hzC⟩
  intro a b c hab hbc hac
  exact hN_le (hC_all3 a (by rw [hC_univ]; exact Finset.mem_univ a)
    b (by rw [hC_univ]; exact Finset.mem_univ b)
    c (by rw [hC_univ]; exact Finset.mem_univ c) hab hbc hac)

lemma swap_mul_swap_mem_of_all_threeCycles {p : ℕ} {H : Subgroup (Equiv.Perm (Fin p))}
    (h3 : ∀ a b c : Fin p, a ≠ b → b ≠ c → a ≠ c → threeCycle a b c ∈ H)
    {a b c d : Fin p} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ H := by
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; rw [Equiv.swap_mul_self]; exact Subgroup.one_mem H
    · exact h3 a d b hcd (Ne.symm hbd) hab
  · by_cases had : a = d
    · subst had
      rw [Equiv.swap_comm c a]
      by_cases hbc : b = c
      · subst hbc; rw [Equiv.swap_mul_self]; exact Subgroup.one_mem H
      · exact h3 a c b (Ne.symm hcd) (Ne.symm hbc) hab
    · by_cases hbc : b = c
      · subst hbc
        rw [Equiv.swap_comm a b]
        exact h3 b d a hcd (Ne.symm had) (Ne.symm hab)
      · by_cases hbd : b = d
        · subst hbd
          rw [Equiv.swap_comm a b, Equiv.swap_comm c b]
          exact h3 b c a (Ne.symm hcd) (Ne.symm hac) (Ne.symm hab)
        · have hsplit : Equiv.swap a b * Equiv.swap c d =
              (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d) := by
            rw [mul_assoc, ← mul_assoc (Equiv.swap b c), Equiv.swap_mul_self, one_mul]
          rw [hsplit]
          have h1 : Equiv.swap a b * Equiv.swap b c ∈ H := by
            rw [Equiv.swap_comm a b]; exact h3 b c a hbc (Ne.symm hac) (Ne.symm hab)
          have h2 : Equiv.swap b c * Equiv.swap c d ∈ H := by
            rw [Equiv.swap_comm b c]; exact h3 c d b hcd (Ne.symm hbd) (Ne.symm hbc)
          exact Subgroup.mul_mem H h1 h2

lemma pRev_eq_prod_swaps {p : ℕ} (_hp_odd : p % 2 = 1) :
    ∀ t : ℕ, t ≤ p / 2 →
      ∃ L : List (Equiv.Perm (Fin p)), L.length = t ∧
        (∀ s ∈ L, s.IsSwap) ∧
        (∀ i : Fin p,
          (if i.val < t ∨ p - t ≤ i.val then ⟨p - 1 - i.val, by omega⟩ else i) = L.prod i) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨[], rfl, by simp, ?_⟩
    intro i
    simp only [List.prod_nil, Equiv.Perm.one_apply]
    have hnot : ¬ (i.val < 0 ∨ p - 0 ≤ i.val) := by have := i.isLt; omega
    simp
  | succ t ih =>
    intro ht
    obtain ⟨L, hlen, hsw, happ⟩ := ih (by omega)
    let x : Fin p := ⟨t, by omega⟩
    let y : Fin p := ⟨p - 1 - t, by omega⟩
    have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; dsimp [x, y] at this; omega
    refine ⟨Equiv.swap x y :: L, by simp [hlen], ?_, ?_⟩
    · intro s hs
      rw [List.mem_cons] at hs
      rcases hs with rfl | hsL
      · exact ⟨x, y, hxy, rfl⟩
      · exact hsw s hsL
    · intro i
      rw [List.prod_cons, Equiv.Perm.mul_apply, ← happ i]
      by_cases hi1 : i.val < t ∨ p - t ≤ i.val
      · have hi2 : i.val < t + 1 ∨ p - (t + 1) ≤ i.val := by omega
        simp only [hi1, hi2, ↓reduceIte]
        have hne_x : (⟨p - 1 - i.val, by omega⟩ : Fin p) ≠ x := by
          intro h; have := congrArg Fin.val h; dsimp [x] at this; omega
        have hne_y : (⟨p - 1 - i.val, by omega⟩ : Fin p) ≠ y := by
          intro h; have := congrArg Fin.val h; dsimp [y] at this; omega
        exact (Equiv.swap_apply_of_ne_of_ne hne_x hne_y).symm
      · simp only [hi1, ↓reduceIte]
        by_cases hix : i = x
        · rw [hix]
          have hi2 : x.val < t + 1 ∨ p - (t + 1) ≤ x.val := by dsimp [x]; omega
          simp only [hi2, ↓reduceIte, Equiv.swap_apply_left]
          exact Fin.ext rfl
        · by_cases hiy : i = y
          · rw [hiy]
            have hi2 : y.val < t + 1 ∨ p - (t + 1) ≤ y.val := by dsimp [y]; omega
            simp only [hi2, ↓reduceIte, Equiv.swap_apply_right]
            apply Fin.ext; dsimp [x, y]; omega
          · have hi2 : ¬ (i.val < t + 1 ∨ p - (t + 1) ≤ i.val) := by
              have h1 : i.val ≠ t := fun h => hix (Fin.ext h)
              have h2 : i.val ≠ p - 1 - t := fun h => hiy (Fin.ext h)
              omega
            simp only [hi2, ↓reduceIte]
            exact (Equiv.swap_apply_of_ne_of_ne hix hiy).symm

lemma prod_even_swaps_mem {p : ℕ} {H : Subgroup (Equiv.Perm (Fin p))}
    (h3 : ∀ a b c : Fin p, a ≠ b → b ≠ c → a ≠ c → threeCycle a b c ∈ H) :
    ∀ n : ℕ, ∀ L : List (Equiv.Perm (Fin p)), L.length = 2 * n →
      (∀ s ∈ L, s.IsSwap) → L.prod ∈ H := by
  intro n
  induction n with
  | zero =>
    intro L hlen _
    rcases L with _ | ⟨_, _⟩
    · exact Subgroup.one_mem H
    · simp at hlen
  | succ n ih =>
    intro L hlen hsw
    rcases L with _ | ⟨s1, _ | ⟨s2, L'⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · rw [List.prod_cons, List.prod_cons, ← mul_assoc]
      rcases hsw s1 (by simp) with ⟨a, b, hab, rfl⟩
      rcases hsw s2 (by simp) with ⟨c, d, hcd, rfl⟩
      have h12 : Equiv.swap a b * Equiv.swap c d ∈ H :=
        swap_mul_swap_mem_of_all_threeCycles h3 hab hcd
      have hL' : L'.prod ∈ H :=
        ih L' (by simp at hlen; omega) (fun s hs => hsw s (by simp [hs]))
      exact Subgroup.mul_mem H h12 hL'

lemma tripleSubgroup_eq_top {p d k : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p)
    (hp_big : 10 * k ^ 5 + 100 < p) (hp4 : p % 4 = 3)
    (hd1 : 1 ≤ d) (hdk : d ≤ k + 1) (hcop : Nat.Coprime (p - k) d) :
    tripleSubgroup p (p - d) k (by omega)
      (by have : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k; omega) = ⊤ := by
  have hk5 : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k
  have hk_le_big : k + d < p := by omega
  let H := tripleSubgroup p (p - d) k (by omega) (by omega)
  have htrans := tripleSubgroup_transitive hk hd1 hdk hk_le_big hcop
  obtain ⟨a0, b0, c0, hab0, hbc0, hac0, h3_0⟩ :=
    tripleSubgroup_exists_threeCycle hk hp hp_big hd1 hdk hcop
  have hall3 := all_threeCycles_of_prime_trans hp htrans a0 b0 c0 hab0 hbc0 hac0 h3_0
  have hrp_mem : pRev p p le_rfl ∈ H := Subgroup.subset_closure (by simp)
  obtain ⟨L, hL_len, hL_sw, hL_app⟩ := pRev_eq_prod_swaps (by omega : p % 2 = 1) (p / 2) le_rfl
  have hrp_eq : pRev p p le_rfl = L.prod := by
    ext i
    have h1 := hL_app i
    rw [pRev_apply_lt le_rfl i i.isLt]
    by_cases hi : i.val < p / 2 ∨ p - p / 2 ≤ i.val
    · simp only [hi, ↓reduceIte] at h1
      exact congrArg Fin.val h1
    · simp only [hi, ↓reduceIte] at h1
      have hi_mid : i.val = p / 2 := by omega
      rw [← h1]; omega
  have hall_swaps : ∀ s : Equiv.Perm (Fin p), s.IsSwap → s ∈ H := by
    intro s hs
    have heven : (s :: L).length = 2 * ((p / 2 + 1) / 2) := by
      simp [hL_len]; omega
    have hprod_mem : (s :: L).prod ∈ H :=
      prod_even_swaps_mem hall3 ((p / 2 + 1) / 2) (s :: L) heven (fun t ht => by
        rw [List.mem_cons] at ht; rcases ht with rfl | htL
        · exact hs
        · exact hL_sw t htL)
    rw [List.prod_cons, ← hrp_eq] at hprod_mem
    have : s = (s * pRev p p le_rfl) * (pRev p p le_rfl)⁻¹ := by group
    rw [this]
    exact Subgroup.mul_mem H hprod_mem (Subgroup.inv_mem H hrp_mem)
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  intro s hs
  exact hall_swaps s hs

/-! Part 2.5: Attainment theorem -/

theorem exists_middleCount_eq_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ n : ℕ, k + 1 < n ∧
      Nat.card {m : Fin n //
        ∃ hkm : k < m.val, tripleSubgroup n m.val k m.isLt hkm = ⊤} =
        if k % 2 = 0 then k + 1 else (k + 1) / 2 := by
  classical
  obtain ⟨p, hp_big, hp_pr, hp4, hcop_all⟩ := exists_good_prime hk
  have hk5 : k ≤ k ^ 5 := Nat.le_self_pow (by omega) k
  have hkp1 : k + 1 < p := by omega
  refine ⟨p, hkp1, le_antisymm (middleCount_le_bound hk hkp1) ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := (Finset.univ : Finset (Fin p)).filter
    (fun m => ∃ hkm : k < m.val, tripleSubgroup p m.val k m.isLt hkm = ⊤)
  change (if k % 2 = 0 then k + 1 else (k + 1) / 2) ≤ S.card
  by_cases hk_even : k % 2 = 0
  · simp only [hk_even, ↓reduceIte]
    let f : ℕ → Fin p := fun d => ⟨p - (d + 1), by omega⟩
    have hf_inj : Set.InjOn f (Finset.range (k + 1)) := by
      intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hd1 hd2
      have hv := congrArg Fin.val heq
      dsimp [f] at hv
      omega
    have hf_sub : (Finset.range (k + 1)).image f ⊆ S := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨d0, hd0, rfl⟩
      rw [Finset.mem_range] at hd0
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hd1 : 1 ≤ d0 + 1 := by omega
      have hdk : d0 + 1 ≤ k + 1 := by omega
      have hcop := hcop_all (d0 + 1) hd1 hdk (by omega)
      have hkm : k < (f d0).val := by dsimp [f]; omega
      exact ⟨hkm, tripleSubgroup_eq_top hk hp_pr hp_big hp4 hd1 hdk hcop⟩
    calc k + 1 = (Finset.range (k + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (k + 1)).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ S.card := Finset.card_le_card hf_sub
  · simp only [hk_even, ↓reduceIte]
    have hk_odd : k % 2 = 1 := by omega
    let f : ℕ → Fin p := fun j => ⟨p - (2 * j + 1), by omega⟩
    have hf_inj : Set.InjOn f (Finset.range ((k + 1) / 2)) := by
      intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      have hv := congrArg Fin.val heq
      dsimp [f] at hv
      omega
    have hf_sub : (Finset.range ((k + 1) / 2)).image f ⊆ S := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hd1 : 1 ≤ 2 * j + 1 := by omega
      have hdk : 2 * j + 1 ≤ k + 1 := by omega
      have hcop := hcop_all (2 * j + 1) hd1 hdk (fun _ => by omega)
      have hkm : k < (f j).val := by dsimp [f]; omega
      exact ⟨hkm, tripleSubgroup_eq_top hk hp_pr hp_big hp4 hd1 hdk hcop⟩
    calc (k + 1) / 2 = (Finset.range ((k + 1) / 2)).card := (Finset.card_range _).symm
      _ = ((Finset.range ((k + 1) / 2)).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ S.card := Finset.card_le_card hf_sub

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  dsimp only
  refine ⟨fun n hn => ?_, ?_⟩
  · exact middleCount_le_bound hk hn
  · exact exists_middleCount_eq_bound hk
