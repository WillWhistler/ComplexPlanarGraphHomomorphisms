module

public import SymPlGH.Paper.Section14RecordSeedState
public import SymPlGH.Paper.Section14RecordEntrance
public import SymPlGH.Decision.Even.Open.SeedBuildGood
public import SymPlGH.Even.Direct.Seed.SeedBoardPlanar
public import SymPlGH.Even.Direct.Seed.SeedFieldedValue

/-!
# The seed map of an instance (Lemma 14.21)

The diagram `D₀` of Lemma 14.21 is drawn on the plane map of the instance. Its seed map (`instSeedMap`) has one vertex
for every site, of half-degree the number of its shaded darts; the darts of a site are numbered from its root
(`siteRoot`, the dart that the rotation takes to the first of its shaded darts) in the order of the inverse rotation
(`instDart`); the pairing and the colours of the faces are those of the map. The faces are listed along the face walk
from their least dart of the left shore (`faceStarts` for the unshaded faces, `blackStarts` for the shaded ones); the
first unshaded face is the outer face. The records of the seed map are those of a state, and every unshaded face is
listed from a dart of the left shore (`instSeedMap_ugood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open SymPlGH.Source.Rows
open scoped BigOperators

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (x : Input D)

/-- The darts of the plane map of an instance. -/
abbrev IDart := Fin (board D x).dartCount

/-- The rotation as a permutation. -/
def rotP : Equiv.Perm (IDart x) := (board D x).rotationPermutation (board_wellFormed x)

/-- The pairing as a permutation. -/
def pairP : Equiv.Perm (IDart x) := (board D x).pairingPermutation (board_wellFormed x)

/-- The site of a dart. -/
abbrev ihost (d : IDart x) : PublicExteriorSite (seedGraph x) := publicBlockFaceHost (seedGraph x) d

/-- The colour of the face of a dart. -/
abbrev icol (d : IDart x) : Bool := computedCheckerboardBit (board D x) d

theorem rotP_apply (d : IDart x) : rotP x d = (board D x).rotation d := rfl

theorem pairP_apply (d : IDart x) : pairP x d = (board D x).pairing d := rfl

theorem facePerm_eq : facePerm x = rotP x * pairP x := by
  ext d
  simp only [facePerm, MapCode.facePermutation_apply, Equiv.Perm.mul_apply, rotP_apply, pairP_apply]
  rfl

theorem pairP_invol : Function.Involutive (pairP x) := (board_wellFormed x).2.1

theorem rotP_rotP_inv (d : IDart x) : rotP x ((rotP x)⁻¹ d) = d := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

theorem vertexRows_rotP : VertexRows (⇑(rotP x)) (boardRows x) := by
  have h := board_vertexRows x (board_wellFormed x)
  have e : (⇑(rotP x)) = (board D x).rotation := funext fun d => rotP_apply x d
  rw [e]
  exact h

attribute [local irreducible] rotP pairP halfDegree facePerm

theorem icol_rot (d : IDart x) : icol x (rotP x d) = !icol x d := by
  rw [rotP_apply]; exact black_rotation x d

theorem icol_rot_inv (d : IDart x) : icol x ((rotP x)⁻¹ d) = !icol x d := by
  have h := icol_rot x ((rotP x)⁻¹ d)
  rw [rotP_rotP_inv] at h
  rw [h, Bool.not_not]

theorem icol_pair (d : IDart x) : icol x (pairP x d) = !icol x d := by
  rw [pairP_apply]; exact black_pairing x d

theorem icol_face (d : IDart x) : icol x (rotP x (pairP x d)) = icol x d := by
  rw [rotP_apply, pairP_apply]; exact black_face x d

theorem ihost_rot (d : IDart x) : ihost x (rotP x d) = ihost x d := by
  rw [rotP_apply]; exact host_rotation x d

theorem ihost_rot_inv (d : IDart x) : ihost x ((rotP x)⁻¹ d) = ihost x d := by
  have h := ihost_rot x ((rotP x)⁻¹ d)
  rw [rotP_rotP_inv] at h
  exact h.symm

theorem shore_pair (d : IDart x) : shoreSide (ihost x (pairP x d)) = !shoreSide (ihost x d) := by
  rw [pairP_apply]; exact host_shore_pairing x d

theorem shore_face (d : IDart x) : shoreSide (ihost x (rotP x (pairP x d))) = !shoreSide (ihost x d) := by
  rw [ihost_rot, shore_pair]

/-- **The rotation cycles are the sites.** -/
theorem sameCycle_rotP (a b : IDart x) : (rotP x).SameCycle a b ↔ ihost x a = ihost x b := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ihost_rot, ih]
  · intro h
    have well := board_wellFormed x
    have ha : a ∈ boardRow x (ihost x a) := (mem_boardRow x _ a).mpr rfl
    have hb : b ∈ boardRow x (ihost x a) := (mem_boardRow x _ b).mpr h.symm
    exact sameCycle_of_mem_vertexRow (vertexRows_rotP x) (boardRow_mem x _) ha hb

/-! ## The darts of a site -/

theorem headD_mem_siteBlacks (v : PublicExteriorSite (seedGraph x)) : (siteBlacks x v).headD 0 ∈ siteBlacks x v := by
  have h := seed_live x v
  cases hl : siteBlacks x v with
  | nil => exact absurd hl h
  | cons a l => simp

/-- The first shaded dart of a site. -/
def firstBlack (v : PublicExteriorSite (seedGraph x)) : IDart x :=
  ⟨(siteBlacks x v).headD 0, ((mem_siteBlacks x v _).mp (headD_mem_siteBlacks x v)).1⟩

theorem firstBlack_host (v : PublicExteriorSite (seedGraph x)) : ihost x (firstBlack x v) = v :=
  ((mem_siteBlacks x v _).mp (headD_mem_siteBlacks x v)).2.2

theorem firstBlack_col (v : PublicExteriorSite (seedGraph x)) : icol x (firstBlack x v) = true :=
  ((mem_siteBlacks x v _).mp (headD_mem_siteBlacks x v)).2.1

/-- **The root dart of a site**, as a dart. -/
def iroot (v : PublicExteriorSite (seedGraph x)) : IDart x := rotP x (firstBlack x v)

theorem siteRoot_eq (v : PublicExteriorSite (seedGraph x)) : siteRoot x v = (iroot x v).val := by
  unfold siteRoot rotNum iroot
  rw [dif_pos ((mem_siteBlacks x v _).mp (headD_mem_siteBlacks x v)).1, rotP_apply]
  exact congrArg (fun d => ((board D x).rotation d).val) rfl

theorem iroot_host (v : PublicExteriorSite (seedGraph x)) : ihost x (iroot x v) = v := by
  rw [iroot, ihost_rot, firstBlack_host]

/-- **The corner at the root is shaded.** -/
theorem iroot_col (v : PublicExteriorSite (seedGraph x)) : icol x (rotP x (iroot x v)) = true := by
  rw [iroot, icol_rot, icol_rot, Bool.not_not, firstBlack_col]

/-- The darts of a site from its root, in the order of the inverse rotation. -/
def vlist (v : PublicExteriorSite (seedGraph x)) : List (IDart x) := orbitList (rotP x)⁻¹ (iroot x v)

theorem isCycleList_vlist (v : PublicExteriorSite (seedGraph x)) : IsCycleList (rotP x)⁻¹ (vlist x v) :=
  isCycleList_orbitList _ _

theorem mem_vlist (v : PublicExteriorSite (seedGraph x)) (d : IDart x) : d ∈ vlist x v ↔ ihost x d = v := by
  rw [vlist, mem_orbitList, Equiv.Perm.sameCycle_inv, sameCycle_rotP, iroot_host, eq_comm]

theorem length_vlist (v : PublicExteriorSite (seedGraph x)) : (vlist x v).length = 2 * halfDegree x v := by
  rw [vlist, length_orbitList, halfDegree, two_mul_siteBlacks, ← card_hosted]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.sameCycle_inv, sameCycle_rotP, iroot_host]
  exact eq_comm

theorem halfDegree_pos (v : PublicExteriorSite (seedGraph x)) : 1 ≤ halfDegree x v := by
  have := seed_live x v
  unfold halfDegree
  cases hl : siteBlacks x v with
  | nil => exact absurd hl this
  | cons a l => simp

/-- The dart numbered `i` at a site. -/
def dartAt (d : SeedDart (halfDegree x)) : IDart x :=
  (vlist x d.1)[d.2.val]'(by rw [length_vlist]; exact d.2.isLt)

theorem dartAt_eq (d : SeedDart (halfDegree x)) : dartAt x d = ((rotP x)⁻¹ ^ d.2.val) (iroot x d.1) := by
  simp only [dartAt, vlist, orbitList, List.getElem_map, List.getElem_range]

theorem host_dartAt (d : SeedDart (halfDegree x)) : ihost x (dartAt x d) = d.1 :=
  (mem_vlist x d.1 _).mp (List.getElem_mem _)

theorem dartAt_injective : Function.Injective (dartAt x) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  have hv : v = w := (host_dartAt x ⟨v, i⟩).symm.trans ((congrArg (ihost x) h).trans (host_dartAt x ⟨w, j⟩))
  subst hv
  have hij : i.val = j.val := ((isCycleList_vlist x v).nodup.getElem_inj_iff).mp h
  have : i = j := Fin.ext hij
  subst this
  rfl

theorem dartAt_surjective : Function.Surjective (dartAt x) := by
  intro d
  obtain ⟨i, hi, hd⟩ := List.getElem_of_mem ((mem_vlist x (ihost x d) d).mpr rfl)
  exact ⟨⟨ihost x d, ⟨i, by rw [← length_vlist]; exact hi⟩⟩, hd⟩

/-- **The numbering of the darts** of the seed map of an instance. -/
def instDart : SeedDart (halfDegree x) ≃ IDart x :=
  Equiv.ofBijective (dartAt x) ⟨dartAt_injective x, dartAt_surjective x⟩

theorem instDart_apply (d : SeedDart (halfDegree x)) : instDart x d = dartAt x d := rfl

theorem host_instDart (d : SeedDart (halfDegree x)) : ihost x (instDart x d) = d.1 := host_dartAt x d

theorem instDart_seedLeft_inv (d : SeedDart (halfDegree x)) :
    instDart x ((seedLeft (halfDegree x))⁻¹ d) = (rotP x)⁻¹ (instDart x d) := by
  obtain ⟨v, i⟩ := d
  have hs : (seedLeft (halfDegree x))⁻¹ ⟨v, i⟩ = ⟨v, finRotate _ i⟩ := by
    change (Equiv.sigmaCongrRight fun v => (finRotate (2 * halfDegree x v)).symm).symm ⟨v, i⟩ = _
    rw [Equiv.sigmaCongrRight_symm]
    simp
  rw [hs, instDart_apply, instDart_apply, dartAt, dartAt]
  have hc := (isCycleList_vlist x v).2.2 i.val (by rw [length_vlist]; exact i.isLt)
  rw [hc]
  congr 1
  rw [finRotate_val, length_vlist]

theorem instDart_seedLeft (d : SeedDart (halfDegree x)) :
    instDart x (seedLeft (halfDegree x) d) = rotP x (instDart x d) := by
  have h := instDart_seedLeft_inv x (seedLeft (halfDegree x) d)
  rw [show (seedLeft (halfDegree x))⁻¹ (seedLeft (halfDegree x) d) = d from
    (seedLeft (halfDegree x)).symm_apply_apply d] at h
  rw [h, show rotP x ((rotP x)⁻¹ (instDart x (seedLeft (halfDegree x) d))) =
    instDart x (seedLeft (halfDegree x) d) from (rotP x).apply_symm_apply _]

/-! ## The faces -/

/-- The site of a dart is at the left shore. -/
theorem atLeft_iff (d : IDart x) : AtLeft x d ↔ shoreSide (ihost x d) = false := by
  unfold AtLeft
  cases h : publicBlockFaceHost (seedGraph x) d <;> simp [shoreSide, h]

/-- **The first dart of a face of the colour `c`**: a dart of the left shore of that colour, the least such dart of
its face. -/
def IsStart (c : Bool) (d : IDart x) : Prop :=
  icol x d = c ∧ AtLeft x d ∧ ∀ e, (facePerm x).SameCycle d e → AtLeft x e → d ≤ e

open Classical in
/-- The first darts of the faces of the colour `c`, in increasing order. -/
def starts (c : Bool) : List (IDart x) := (List.finRange (board D x).dartCount).filter fun d => decide (IsStart x c d)

/-- The first darts of the shaded faces. -/
def blackStarts : List (IDart x) := starts x true

theorem faceStarts_eq : faceStarts x = starts x false := rfl

theorem mem_starts (c : Bool) (d : IDart x) : d ∈ starts x c ↔ IsStart x c d := by
  simp [starts]

theorem starts_nodup (c : Bool) : (starts x c).Nodup := (List.nodup_finRange _).filter _

theorem faceWalk_eq (d : IDart x) : faceWalk x d = orbitList (facePerm x) d := rfl

theorem icol_facePerm_pow (k : ℕ) (d : IDart x) : icol x ((facePerm x ^ k) d) = icol x d := by
  rw [facePerm_eq]
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, icol_face, ih]

theorem icol_of_sameCycle {d e : IDart x} (h : (facePerm x).SameCycle d e) : icol x e = icol x d := by
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  rw [← hk, icol_facePerm_pow]

/-- **Every face has a first dart**: its least dart of the left shore. -/
theorem exists_start (y : IDart x) : ∃ d, IsStart x (icol x y) d ∧ (facePerm x).SameCycle d y := by
  classical
  let S : Finset (IDart x) := Finset.univ.filter fun e => (facePerm x).SameCycle y e ∧ AtLeft x e
  have hne : S.Nonempty := by
    by_cases hy : AtLeft x y
    · exact ⟨y, by simp [S, hy, Equiv.Perm.SameCycle.refl]⟩
    · refine ⟨facePerm x y, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨1, by simp⟩, ?_⟩
      rw [atLeft_iff] at hy ⊢
      rw [facePerm_eq, Equiv.Perm.mul_apply, shore_face]
      simpa using hy
  let d := S.min' hne
  have hd : d ∈ S := S.min'_mem hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  refine ⟨d, ⟨?_, hd.2, fun e he hel => ?_⟩, hd.1.symm⟩
  · exact icol_of_sameCycle x hd.1
  · exact S.min'_le e (by simp [S, hd.1.trans he, hel])

theorem start_unique {c c' : Bool} {d e : IDart x} (hd : IsStart x c d) (he : IsStart x c' e)
    (h : (facePerm x).SameCycle d e) : d = e :=
  le_antisymm (hd.2.2 e h he.2.1) (he.2.2 d h.symm hd.2.1)

/-- **The walks of distinct first darts are disjoint.** -/
theorem nodup_flatMap_walks (S : List (IDart x)) (hS : S.Nodup) (hs : ∀ d ∈ S, ∃ c, IsStart x c d) :
    (S.flatMap (faceWalk x)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun d _ => ?_, ?_⟩
  · rw [faceWalk_eq]; exact (isCycleList_orbitList _ _).nodup
  · refine hS.pairwise_of_forall_ne fun d hd e he hne => ?_
    rw [Function.onFun, List.disjoint_iff_ne]
    rintro a ha b hb rfl
    rw [faceWalk_eq, mem_orbitList] at ha hb
    obtain ⟨c, hc⟩ := hs d hd
    obtain ⟨c', hc'⟩ := hs e he
    exact hne (start_unique x hc hc' (ha.trans hb.symm))

/-! ## The seed map -/

/-- A face listed along the walk from a dart, at the seed darts. -/
def faceList (d : IDart x) : List (SeedDart (halfDegree x)) := (faceWalk x d).map (instDart x).symm

/-- The outer face: the first unshaded face. -/
def outerList : List (IDart x) → List (SeedDart (halfDegree x))
  | [] => []
  | d :: _ => faceList x d

theorem dartCount_pos : 0 < (board D x).dartCount := by
  have h1 := count_dartCode x
  have h2 := edges_pos x
  simp only [dartCode] at h1
  omega

/-- A site (the ports of a seed map are not read without marks). -/
def aSite : PublicExteriorSite (seedGraph x) := ihost x ⟨0, dartCount_pos x⟩

theorem instDart_right (d : SeedDart (halfDegree x)) :
    instDart x ((instDart x).symm.permCongr (pairP x) d) = pairP x (instDart x d) := by
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem shore_instDart_right (d : SeedDart (halfDegree x)) :
    shoreSide ((instDart x).symm.permCongr (pairP x) d).1 = !shoreSide d.1 := by
  have h := shore_pair x (instDart x d)
  rwa [← instDart_right, host_instDart, host_instDart] at h

theorem icol_instDart_face (d : SeedDart (halfDegree x)) :
    icol x (instDart x ((seedLeft (halfDegree x) * (instDart x).symm.permCongr (pairP x)) d)) =
      icol x (instDart x d) := by
  rw [Equiv.Perm.mul_apply, instDart_seedLeft, instDart_right]
  exact icol_face x _

theorem icol_instDart_right (d : SeedDart (halfDegree x)) :
    icol x (instDart x ((instDart x).symm.permCongr (pairP x) d)) = !icol x (instDart x d) := by
  rw [instDart_right]
  exact icol_pair x _

theorem instDart_right_invol (d : SeedDart (halfDegree x)) :
    (instDart x).symm.permCongr (pairP x) ((instDart x).symm.permCongr (pairP x) d) = d := by
  apply (instDart x).injective
  rw [instDart_right, instDart_right]
  exact pairP_invol x _

/-- **The seed map of an instance.** -/
def instSeedMap : SeedMap (PublicExteriorSite (seedGraph x)) where
  half := halfDegree x
  half_pos := halfDegree_pos x
  shore := shoreSide
  right := (instDart x).symm.permCongr (pairP x)
  colour d := icol x (instDart x d)
  right_invol := instDart_right_invol x
  shore_right := shore_instDart_right x
  colour_face := icol_instDart_face x
  colour_right := icol_instDart_right x
  blacks := (blackStarts x).map (faceList x)
  whites := (faceStarts x).tail.map (faceList x)
  outer := outerList x (faceStarts x)
  port₁ := aSite x
  port₂ := aSite x

end Instance

end SymPlGH.Paper.Section14Record
