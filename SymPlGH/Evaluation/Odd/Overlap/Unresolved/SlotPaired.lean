module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotAssembly

/-!
# Paired slot types and the group bases of the others

See Section 15.

A slot type is non-paired when it is the labelled slot of a site of positive spin (`IsR`) or a
padding slot (`IsPad`). The labelled slot of the site `t` carries the group basis of
`slotBasis_isProjective` (`slotGB`); a padding slot, of spin one, carries the trivial basis
(`padGB`). On the rest of a reordered block the first slots are the labelled slots of the sites and
the others are padding (`rword_pad`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F)

set_option backward.proofsInPublic true in
/-- The labelled slot type of a site of positive spin. -/
def IsR (f : Fin Z.S'.types) : Prop := ∃ t, Z.factor t Z.rslot = f ∧ 0 < S.spin t

set_option backward.proofsInPublic true in
/-- A padding slot type. -/
def IsPad (f : Fin Z.S'.types) : Prop :=
  ∃ t j, Z.factor t j = f ∧ j ≠ Z.rslot ∧ ∀ i, Unlab (F t) i → Z.slot t i ≠ j

set_option backward.proofsInPublic true in
open Classical in
/-- The paired slot types: neither labelled slots of sites of positive spin nor padding. -/
def slotPaired (f : Fin Z.S'.types) : Bool := if IsR Z f ∨ IsPad Z f then false else true

set_option backward.proofsInPublic true in
/-- A slot type is unpaired exactly when it is a rest type or a pad type. -/
theorem slotPaired_false {f : Fin Z.S'.types} : slotPaired Z f = false ↔ IsR Z f ∨ IsPad Z f := by
  unfold slotPaired; split_ifs with h <;> simp [h]

set_option backward.proofsInPublic true in
/-- A pad type is not a rest type. -/
theorem not_isR_of_isPad {f : Fin Z.S'.types} (h : IsPad Z f) : ¬ IsR Z f := by
  rintro ⟨t', ht', -⟩
  obtain ⟨t, j, ht, hj, -⟩ := h
  exact hj (Z.factor_injective t j t' Z.rslot (ht.trans ht'.symm)).2

set_option backward.proofsInPublic true in
/-- A pad type has spin one. -/
theorem spin_of_isPad {f : Fin Z.S'.types} (h : IsPad Z f) : Z.S'.spin f = 1 := by
  obtain ⟨t, j, rfl, hj, hs⟩ := h
  exact Z.pad t j hj hs

set_option backward.proofsInPublic true in
/-- The factor type of an unlabelled slot is paired. -/
theorem slotPaired_slot (t : Fin S.types) (i : Fin (F t).m) (hi : Unlab (F t) i) :
    slotPaired Z (Z.factor t (Z.slot t i)) = true := by
  classical
  have : ¬ (IsR Z (Z.factor t (Z.slot t i)) ∨ IsPad Z (Z.factor t (Z.slot t i))) := by
    rintro (⟨t', ht', -⟩ | ⟨t', j, ht', hj, hs⟩)
    · exact Z.slot_ne t i hi (Z.factor_injective _ _ _ _ ht').2.symm
    · obtain ⟨e1, e2⟩ := Z.factor_injective _ _ _ _ ht'
      subst e1
      exact hs i hi e2.symm
  unfold slotPaired
  rw [ite_of_not this]

set_option backward.proofsInPublic true in
/-- The group basis of the labelled slot of a site. -/
def slotGB (LG : ∀ t, LabelledGroup (F t)) (t : Fin S.types) (hn : 0 < S.spin t) :
    GroupBasis Z.S' (Z.factor t Z.rslot) where
  D := (LG t).D × (QF Z t → ZMod 2)
  u := slotBasisU Z t (LG t)
  deg := slotBasisDeg Z t (LG t)
  basis := slotBasis_isProjective Z t (LG t) hn
  card := by convert card_slotBasis Z t hn (LG t)

set_option backward.proofsInPublic true in
/-- The trivial group basis of a slot type of spin one. -/
def padGB (f : Fin Z.S'.types) (h1 : Z.S'.spin f = 1) : GroupBasis Z.S' f where
  D := Unit
  u := fun _ => 1
  deg := fun _ => 0
  basis :=
    { unitary := fun _ => by simp
      unit := rfl
      homogeneous := fun _ a b hab => by
        have hab' : a = b := by
          by_contra h; exact hab (Matrix.one_apply_ne h)
        subst hab'
        rcases Algebra.Super.zmod2_cases (sitePar Z.S' f a) with e | e <;> rw [e] <;> decide
      law := fun _ _ => ⟨1, by simp⟩
      orth := fun g h hgh => absurd (Subsingleton.elim g h) hgh
      algebraic := fun _ a b => by
        by_cases h : a = b
        · subst h; rw [Matrix.one_apply_eq]; exact isAlgebraic_one
        · rw [Matrix.one_apply_ne h]; exact isAlgebraic_zero }
  card := by rw [h1]; rfl

set_option backward.proofsInPublic true in
open Classical in
/-- **The group bases of the non-paired slot types.** -/
def slotG (LG : ∀ t, LabelledGroup (F t)) (f : Fin Z.S'.types) (hf : slotPaired Z f = false) :
    GroupBasis Z.S' f :=
  if hR : IsR Z f then
    (Classical.choose_spec hR).1 ▸ slotGB Z LG (Classical.choose hR) (Classical.choose_spec hR).2
  else
    padGB Z f (spin_of_isPad Z (((slotPaired_false Z).mp hf).resolve_left hR))

set_option backward.proofsInPublic true in
/-- A property holding for both branches of a dependent choice of group bases holds for the choice. -/
theorem dite_gb {f : Fin Z.S'.types} {P : Prop} {dP : Decidable P} (A : P → GroupBasis Z.S' f)
    (B : ¬ P → GroupBasis Z.S' f) (Q : GroupBasis Z.S' f → Prop) (hA : ∀ h, Q (A h))
    (hB : ∀ h, Q (B h)) : Q (@dite _ P dP A B) := by
  split
  next h => exact hA h
  next h => exact hB h

set_option backward.proofsInPublic true in
/-- Every element of a transported slot group basis is a cast of a slot basis element. -/
theorem slotGB_cast_u (LG : ∀ t, LabelledGroup (F t)) {f : Fin Z.S'.types} :
    ∀ (t' : Fin S.types) (h' : Z.factor t' Z.rslot = f) (hn' : 0 < S.spin t')
      (g : (h' ▸ slotGB Z LG t' hn').D),
      ∃ x : (LG t').D × (QF Z t' → ZMod 2),
        (h' ▸ slotGB Z LG t' hn').u g = castMat h' (slotBasisU Z t' (LG t') x) := by
  intro t' h'
  subst h'
  intro hn' g
  exact ⟨g, rfl⟩

set_option backward.proofsInPublic true in
/-- Cast slot basis elements of two site types with the same rest factor agree with cast basis
    elements of the first. -/
theorem slotBasis_cast (LG : ∀ t, LabelledGroup (F t)) {f : Fin Z.S'.types} (t : Fin S.types)
    (ht : Z.factor t Z.rslot = f) :
    ∀ (t' : Fin S.types) (_ : t' = t) (h' : Z.factor t' Z.rslot = f)
      (x' : (LG t').D × (QF Z t' → ZMod 2)),
      ∃ x : (LG t).D × (QF Z t → ZMod 2),
        castMat h' (slotBasisU Z t' (LG t') x') = castMat ht (slotBasisU Z t (LG t) x) := by
  intro t' htt
  subst htt
  intro h' x'
  exact ⟨x', rfl⟩

set_option backward.proofsInPublic true in
/-- **The basis elements of a labelled slot type.** -/
theorem slotG_rslot (LG : ∀ t, LabelledGroup (F t)) {f : Fin Z.S'.types}
    (hf : slotPaired Z f = false) (t : Fin S.types) (ht : Z.factor t Z.rslot = f)
    (hn : 0 < S.spin t) :
    ∀ g : (slotG Z LG f hf).D, ∃ x : (LG t).D × (QF Z t → ZMod 2),
      (slotG Z LG f hf).u g = castMat ht (slotBasisU Z t (LG t) x) := by
  unfold slotG
  refine dite_gb Z _ _ (fun B => ∀ g : B.D, ∃ x : (LG t).D × (QF Z t → ZMod 2),
    B.u g = castMat ht (slotBasisU Z t (LG t) x)) (fun hR => ?_) (fun hR => absurd ⟨t, ht, hn⟩ hR)
  · intro g
    obtain ⟨x', hx'⟩ := slotGB_cast_u Z LG _ (Classical.choose_spec hR).1
      (Classical.choose_spec hR).2 g
    have htt : Classical.choose hR = t :=
      (Z.factor_injective _ _ _ _ ((Classical.choose_spec hR).1.trans ht.symm)).1
    obtain ⟨x, hx⟩ := slotBasis_cast Z LG t ht _ htt (Classical.choose_spec hR).1 x'
    exact ⟨x, hx'.trans hx⟩

set_option backward.proofsInPublic true in
/-- **The basis elements of a padding slot type.** -/
theorem slotG_pad (LG : ∀ t, LabelledGroup (F t)) {f : Fin Z.S'.types}
    (hf : slotPaired Z f = false) (hpad : IsPad Z f) :
    ∀ g : (slotG Z LG f hf).D, (slotG Z LG f hf).u g = 1 := by
  unfold slotG
  exact dite_gb Z _ _ (fun B => ∀ g : B.D, B.u g = 1)
    (fun hR => absurd hR (not_isR_of_isPad Z hpad)) (fun _ _ => rfl)

set_option backward.proofsInPublic true in
/-- Embedding the identity gives the identity. -/
theorem embedAt_one {S : SiteAlphabet} (u : List (Fin S.types)) (p : Fin u.length) :
    embedAt u p 1 = 1 := by
  have := Erg_eq (w := u) (p := p) rfl (1 : SiteMat S u[p])
  rw [Erg_one rfl] at this
  exact this.symm

/-! ### The rest of a reordered block -/

variable (w : List (Fin S.types)) {partner : Slot F w → Slot F w}
  (hpart : PartnerInvolution partner)

include hpart

set_option backward.proofsInPublic true in
/-- The rest word at `i` is the factor word at the `i`-th rest position. -/
theorem rword_getElem?_rest (i : ℕ) :
    (rword Z w partner)[i]? = ((restPos Z w partner)[i]?).bind fun r => (fw Z w)[r]? := by
  show (restW (firsts Z w partner).length (bword Z w partner))[i]? = _
  rw [restW_eq_drop, List.getElem?_drop, bword_getElem? Z w hpart, blockOrder,
    List.getElem?_append_right (by rw [length_pairPos]; omega), length_pairPos]
  congr 2
  omega

set_option backward.proofsInPublic true in
/-- Every rest position lies in the factor word. -/
theorem mem_rest_lt {r : ℕ} (hr : r ∈ restPos Z w partner) : r < (fw Z w).length := by
  have := (blockOrder_perm Z w hpart).mem_iff.mp (List.mem_append_right _ hr)
  exact List.mem_range.mp this

set_option backward.proofsInPublic true in
/-- The rest positions carry the rest word. -/
theorem restPos_fit :
    (restPos Z w partner).map (fun p => (fw Z w)[p]?) = (rword Z w partner).map some := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, rword_getElem?_rest Z w hpart]
  cases h : (restPos Z w partner)[i]? with
  | none => rfl
  | some r =>
    have hr := mem_rest_lt Z w hpart (List.mem_of_getElem? h)
    simp [List.getElem?_eq_getElem hr]

set_option backward.proofsInPublic true in
/-- **The rest after the labelled slots is padding.** -/
theorem rword_pad (p : ℕ) (hp : p < (rword Z w partner).length) (hn : w.length ≤ p) :
    IsPad Z (rword Z w partner)[p] := by
  classical
  have hrs : (rsPos Z w).length = w.length := by simp [rsPos]
  have h2 : (restPos Z w partner)[p]? = (padPos Z w partner)[p - w.length]? := by
    rw [restPos, List.getElem?_append_right (by omega), hrs]
  have hget := rword_getElem?_rest Z w hpart p
  rw [h2, List.getElem?_eq_getElem hp] at hget
  cases hr : (padPos Z w partner)[p - w.length]? with
  | none => rw [hr] at hget; simp at hget
  | some r =>
    rw [hr, Option.bind_some] at hget
    have hmem := List.mem_of_getElem? hr
    unfold padPos at hmem
    rw [List.mem_filter, List.mem_range] at hmem
    obtain ⟨hrlen, hdec⟩ := hmem
    simp only [decide_eq_true_eq] at hdec
    obtain ⟨hnp, hnr⟩ := hdec
    rw [length_fw] at hrlen
    have hW : 0 < Z.width := by
      rcases Nat.eq_zero_or_pos Z.width with h | h
      · rw [h, mul_zero] at hrlen; omega
      · exact h
    obtain ⟨q, j, hq, hj, rfl⟩ : ∃ q j, q < w.length ∧ j < Z.width ∧ r = q * Z.width + j :=
      ⟨r / Z.width, r % Z.width, (Nat.div_lt_iff_lt_mul hW).mpr hrlen, Nat.mod_lt r hW,
        (Nat.div_add_mod' r Z.width).symm⟩
    have hfw : (fw Z w)[q * Z.width + j]? = some (Z.factor w[(⟨q, hq⟩ : Fin w.length)] ⟨j, hj⟩) := by
      rw [fw_getElem? Z w _ hq _ hj]
      simp [fac, hj]
    rw [hfw] at hget
    have he : (rword Z w partner)[p] = Z.factor w[(⟨q, hq⟩ : Fin w.length)] ⟨j, hj⟩ :=
      Option.some.inj hget
    rw [he]
    refine ⟨w[(⟨q, hq⟩ : Fin w.length)], ⟨j, hj⟩, rfl, ?_, ?_⟩
    · intro e
      apply hnr
      refine List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, ?_⟩
      unfold rpos'
      rw [← e]
    · intro i hi e
      apply hnp
      refine (mem_pairPos Z w hpart).mpr ⟨⟨⟨q, hq⟩, i⟩, hi, ?_⟩
      unfold bpos
      simp only
      rw [e]

set_option backward.proofsInPublic true in
/-- The slot types of the rest are not paired. -/
theorem rword_unpaired (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) :
    ∀ f ∈ rword Z w partner, slotPaired Z f = false := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hf
  rw [slotPaired_false]
  rcases Nat.lt_or_ge p w.length with h | h
  · left
    refine ⟨w[p], ?_, hn ⟨p, h⟩⟩
    exact (rword_getElem Z w hpart ⟨p, h⟩).symm
  · right
    exact rword_pad Z w hpart p hp h

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
