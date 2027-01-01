module

public import SymPlGH.Decision.Compile.Bal.OrdPal.RowLayout
public import SymPlGH.Decision.Compile.Bal.OrdPal.RepSem

/-!
# The listed data of the ordinary branch in row form at a skeleton

Section 43 with Theorem 45.2,
completeness direction.

At a skeleton whose declared slots are those of the ordinary branch (`ordDecl`), the certificate appends the slots of
`ordTail`, with the decoded inputs `J_{T_a} u_a` of the leaves (`ordRin`), and lists the header of its layout, the
rows, the encoding identities, the block and size identities and the identities of the decoding (`ordExtra`). The
completed certificate passes the validity test of the branch (`rowsValid_ordShape`), satisfies its further identities
(`extra_ordShape`), has its literal entries at `L` when the palette entries are good there (`lits_ordShape`), and
passes the linear tests at the readings when the decoded values at the tested word lie in the native span
(`repSem_ordShape`). This gives the listed data of the branch at every skeleton (`skelSupply_ordRows`) when the
appended slots and further identities fit the integers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open RowsTok

universe u v

/-! ### Identities on lists -/

/-- Identities that hold on two lists hold on their append. -/
theorem forall_append_idOK {S : Shape} {A : ℕ → FM} {l₁ l₂ : Ids} (h₁ : ∀ e ∈ l₁, S.IdOK A e)
    (h₂ : ∀ e ∈ l₂, S.IdOK A e) : ∀ e ∈ l₁ ++ l₂, S.IdOK A e := fun e he =>
  (List.mem_append.1 he).elim (h₁ e) (h₂ e)

/-- **The size identities of the actions on a letter code hold** when the actions have its size. -/
theorem idOK_actIds {S : Shape} {A : ℕ → FM} {dd : ℕ} (h : RowsEnc.ActSz S dd) : ∀ e ∈ actIds S dd, S.IdOK A e := by
  intro e he
  simp only [actIds, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at he
  obtain ⟨i, hi, rfl | rfl⟩ := he
  · exact Shape.idOK_sizeId (h i hi).1 (h i hi).2.1
  · exact Shape.idOK_sizeId (h i hi).2.2.1 (h i hi).2.2.2

/-! ### Literal entries of the declared slots and readings of the blocks -/

/-- **The declared slots have their literal entries at `L`** when the palette entries are good there. -/
theorem litsAt_ordDeclAt {c : SheetCode} {L : List ℝ} (J : FM)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j)) :
    ∀ h ∈ ordDeclAt pf c L J, h.LitsAt L := by
  intro h hh
  simp only [ordDeclAt, List.mem_append] at hh
  rcases hh with (hh | hh) | hh
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
    exact litsAt_litSlot (hpal x hx)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hh
    intro lit hl
    cases hl
  · simp only [jSlotsAt, List.mem_cons, List.mem_nil_iff, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> intro lit hl <;> cases hl

section TokRd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {hs : List DSlot} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The encoding blocks of every completed extension of a skeleton read maps of the realized category**
(`TokRd`), at literal basis columns. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.SkelFacts.tokRd_enc_fillUniv
    (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (tl : List DSlot) (extra : List (List MTok × List MTok))
    (bas : List ℕ) (hk : 0 < F.k) (hb : RowsEnc.BasisOK (s := s₀.extend tl extra) (A := s₀.extendA A₀ tl) bas)
    (cs : List ℕ) :
    ∀ q ∈ encBlocks (s₀.extend tl extra).fillUniv bas cs,
      TokRd G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) q.2.2
        ((s₀.extend tl extra).fillUniv.gl' ((s₀.extend tl extra).fillUniv.canonG cs))
        (blkNl (s₀.extend tl extra).fillUniv q.1 q.2.1) := by
  intro q hq
  rw [Shape.encBlocks_extend_fillUniv] at hq
  obtain ⟨X, Y, f, hX, hY, hev⟩ := hF.enc tl extra bas hk hb cs q hq
  rw [Shape.gl'_canonG_extend_fillUniv, Shape.blkNl_extend_fillUniv]
  exact ⟨bimRead G hz f, hev tl extra hb, X, Y, f, hX, hY, rfl⟩

end TokRd

/-! ### The certificate at a skeleton -/

section Instance

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ} {T : OrdLitTableAt pf c L}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  (RT : OrdRealTableAt pf G R D hz T Gs) {s₀ : Shape} {A₀ : ℕ → FM}
  (hF : SkelFacts G R D hz prm bnd (ordDeclAt pf c L T.J) Gs s₀ A₀) (hk : 0 < F.k) (rin : ℕ → FM)

/-- The basis columns of the reference after the skeleton. -/
abbrev bas₀ (s₀ : Shape) : List ℕ := basIdx s₀.mats.length s₀.kdim

/-- The shape of the ordinary supply has literal basis columns. -/
theorem basis_ok₀ : RowsEnc.BasisOK (s := s₀.extend (basisSlots s₀.kdim ++ []) [])
    (A := s₀.extendA A₀ (basisSlots s₀.kdim ++ [])) (bas₀ s₀) :=
  Shape.basisOK_extend s₀ A₀ [] []

/-- The slot of a listed generator of the whole category. -/
def catSlot (s₀ : Shape) (j : ℕ) : ℕ := (s₀.catGens.getD j ([], [], 0)).2.2

/-- **The slot indices of the ordinary certificate at a skeleton.** -/
def ordIdxOfAt (s₀ : Shape) (T : OrdLitTableAt pf c L) (a : ℕ) : OrdIdx where
  N := s₀.mats.length
  k := s₀.kdim
  nl := T.nl
  nr := (oRowsAt pf c T.nl).length
  nbD := (encBlocks s₀ (bas₀ s₀) [a, a]).length
  nb b := (encBlocks s₀ (bas₀ s₀) (List.replicate (T.len b) a)).length

/-- `ordIdxOfAt` at the period of the procedure. -/
abbrev ordIdxOf := @ordIdxOfAt codePeriod

/-- **The layout of the ordinary certificate at a skeleton.** -/
def ordLayAt (s₀ : Shape) : RowsLayout :=
  ordLayoutAt pf c (ordIdxOfAt pf s₀ T RT.codeA) T RT.codeA (fun r => catSlot s₀ (RT.img r)) (catSlot s₀ RT.cupG)
    (catSlot s₀ RT.pG)

/-- `ordLayAt` at the period of the procedure. -/
abbrev ordLay := @ordLayAt codePeriod

/-- **The appended slots of the ordinary certificate at a skeleton**, with the decoded inputs `rin`. -/
def ordTlAt : List DSlot :=
  ordTailAt pf T s₀.kdim (s₀.trL A₀) (s₀.cdim RT.codeA, qOfAt pf c, none, RT.jA)
    (decSlots (qOfAt pf c * qOfAt pf c) (s₀.csz (s₀.gl' (s₀.canonG [RT.codeA, RT.codeA]))) RT.dec
      (hF.blkList hk basis_ok₀ [RT.codeA, RT.codeA]))
    (fun b => colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b) RT.codeA)))) (rin b)
      (hF.blkList hk basis_ok₀ (List.replicate (T.len b) RT.codeA)))

/-- `ordTlAt` at the period of the procedure. -/
abbrev ordTl := @ordTlAt codePeriod

/-- **The further identities of the ordinary certificate at a skeleton**: the header of the layout, the rows,
the encoding identities, the block and size identities and the identities of the decoding. -/
def ordExtraAt : List (List MTok × List MTok) :=
  headerPair (Encodable.encode (ordLayAt pf RT s₀)) :: (rowReq (ordLayAt pf RT s₀) ++
    encReq (s₀.extend (ordTlAt pf RT hF hk rin) []).fillUniv.view (ordLayAt pf RT s₀) ++ blkReq s₀ (ordLayAt pf RT s₀) ++
    sizeReq s₀ (ordLayAt pf RT s₀) ++ ordIdsAt pf c (s₀.extend (ordTlAt pf RT hF hk rin) []).fillUniv (ordLayAt pf RT s₀))

/-- `ordExtraAt` at the period of the procedure. -/
abbrev ordExtra := @ordExtraAt codePeriod

/-- The completed certificate. -/
abbrev ordShapeAt : Shape := (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).fillUniv

/-- `ordShapeAt` at the period of the procedure. -/
abbrev ordShape := @ordShapeAt codePeriod

/-- The layout stored in the ordinary shape is the ordinary layout. -/
theorem layout_ordShapeAt : (ordShapeAt pf RT hF hk rin).layout RowsLayout = some (ordLayAt pf RT s₀) :=
  Shape.layout_of_extra (l := _) rfl

/-- The declared slots of a skeleton are stored at its start. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.SkelFacts.slotsAt_decl {hs : List DSlot}
    (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) : s₀.SlotsAt A₀ 0 hs := fun j hj => by
  simpa using hF.head j hj

/-- Under the skeleton facts, the shape has one category generator per supplied generator. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.SkelFacts.length_catGens {hs : List DSlot}
    (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) : s₀.catGens.length = Gs.length := by
  have h := congrArg List.length hF.cat
  simpa using h

/-- Under the skeleton facts, every supplied generator has a category generator of the shape at its
    slot. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.SkelFacts.catGens_get {hs : List DSlot}
    (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) {j : ℕ}
    (hj : j < Gs.length) : ∃ e ∈ s₀.catGens, e.2.2 = catSlot s₀ j ∧ e.1 = gSrc G R D z Gs j ∧
      e.2.1 = gTgt G R D z Gs j := by
  have hj' : j < s₀.catGens.length := by rw [hF.length_catGens]; exact hj
  refine ⟨s₀.catGens[j], List.getElem_mem hj', ?_, ?_, ?_⟩
  · rw [catSlot, List.getD_eq_getElem _ _ hj']
  · have h := congrArg (fun l => l[j]?) hF.cat
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, gSrc, List.getD_eq_getElem _ _ hj]
  · have h := congrArg (fun l => l[j]?) hF.cat
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2, gTgt, List.getD_eq_getElem _ _ hj]

/-- The ordinary tail is the basis slots followed by the unit, encoding, leaf, coefficient,
    decoding and column slots. -/
theorem ordTail_basis_eqAt (T : OrdLitTableAt pf c L) (k : ℕ) (t : ℕ → ℂ) (jAs : DSlot) (decG : List DSlot)
    (colG : ℕ → List DSlot) : ordTailAt pf T k t jAs decG colG = basisSlots k ++ ([etaSlot k t] ++ [jAs] ++
      leafLitSlotsAt pf T ++ coefSlotsAt pf T ++ decG ++ (List.range T.nl).flatMap colG) := by
  simp [ordTailAt, List.append_assoc]

/-- The palette slots are nonempty. -/
theorem palSlots_ne_nilAt (c : SheetCode) (L : List ℝ) : palSlotsAt pf c L ≠ [] := by
  simp [palSlotsAt, ordPalAt]

/-- No palette slot is empty. -/
theorem palSlots_entry_neAt {c : SheetCode} {L : List ℝ} : ∀ x ∈ palSlotsAt pf c L, x.entry ≠ (0, 0, none) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simp [litSlot, DSlot.entry]

/-- **The validity test of the ordinary branch passes at the completed certificate**, for leaves and the tested
word of at most `dG` letters. -/
theorem rowsValid_ordShapeAt {more : SheetCode → Shape → RowsLayout → Ids}
    {hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2} (hm : more = ordMoreAt pf)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1) :
    rowsValid (ordDataAt pf more hmore) c (ordShapeAt pf RT hF hk rin) = true := by
  unfold rowsValid
  rw [layout_ordShapeAt]
  show rowsValidAt (ordDataAt pf more hmore) c (ordShapeAt pf RT hF hk rin) (ordLayAt pf RT s₀) = true
  have hdecl := hF.slotsAt_decl
  have hpal0 : s₀.SlotsAt A₀ 0 (palSlotsAt pf c L) := (hdecl.left (ds₁ := palSlotsAt pf c L ++ encSlotsAt pf c L T.J)).left
  have hpal : (ordShapeAt pf RT hF hk rin).SlotsAt (s₀.extendA A₀ (ordTlAt pf RT hF hk rin)) 0 (palSlotsAt pf c L) :=
    (hpal0.extend (slotsAt_length_le hpal0 (palSlots_ne_nilAt pf c L) (palSlots_entry_neAt pf)) _ _).fillUniv
  have hmem : ∀ {e}, e ∈ rowReq (ordLayAt pf RT s₀) ++
      encReq (s₀.extend (ordTlAt pf RT hF hk rin) []).fillUniv.view (ordLayAt pf RT s₀) ++ blkReq s₀ (ordLayAt pf RT s₀) ++
      sizeReq s₀ (ordLayAt pf RT s₀) ++ ordIdsAt pf c (s₀.extend (ordTlAt pf RT hF hk rin) []).fillUniv (ordLayAt pf RT s₀) →
      e ∈ (ordShapeAt pf RT hF hk rin).extra := fun h => List.mem_cons_of_mem _ h
  have hlit : ∀ b < T.nl, (((ordShapeAt pf RT hF hk rin).mats.getD ((ordIdxOfAt pf s₀ T RT.codeA).leaf b)
      (0, 0, none)).2.2).isSome = true := by
    intro b hb
    have hl := slotsAt_ordTail_leavesAt pf T (s := s₀) (A₀ := A₀) (k := s₀.kdim) (t := s₀.trL A₀)
      (jAs := (s₀.cdim RT.codeA, qOfAt pf c, none, RT.jA))
      (decG := decSlots (qOfAt pf c * qOfAt pf c) (s₀.csz (s₀.gl' (s₀.canonG [RT.codeA, RT.codeA]))) RT.dec
        (hF.blkList hk basis_ok₀ [RT.codeA, RT.codeA]))
      (colG := fun b => colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b) RT.codeA)))) (rin b)
        (hF.blkList hk basis_ok₀ (List.replicate (T.len b) RT.codeA))) (ordExtraAt pf RT hF hk rin)
    have hb' : b < (leafLitSlotsAt pf T).length := by rw [length_leafLitSlotsAt]; exact hb
    have e : (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).mats.getD
        (s₀.mats.length + s₀.kdim + 2 + b) (0, 0, none) = (leafLitSlotsAt pf T)[b].entry := (hl b hb').1
    show ((s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).mats.getD (s₀.mats.length + s₀.kdim + 2 + b)
      (0, 0, none)).2.2.isSome = true
    rw [e]
    simp [leafLitSlotsAt, litSlot, DSlot.entry]
  have hcat : ∀ g ∈ (ordLayAt pf RT s₀).2.2.2.2.1, ∃ e ∈ (ordShapeAt pf RT hF hk rin).catGens, e.2.2 = g.1 ∧
      olc e.1 = olc g.2.2.1 ∧ olc e.2.1 = olc g.2.2.2 := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 hg
      have hr := mem_oRows_of_zipIdxAt pf T hri
      obtain ⟨e, he, h1, h2', h3⟩ := hF.catGens_get (RT.img_lt r hr)
      exact ⟨e, he, h1, by rw [h2']; exact RT.img_src r hr, by rw [h3]; exact RT.img_tgt r hr⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl
      · obtain ⟨e, he, h1, h2', h3⟩ := hF.catGens_get RT.cup_lt
        exact ⟨e, he, h1, by rw [h2']; exact RT.cup_src, by rw [h3]; exact RT.cup_tgt⟩
      · obtain ⟨e, he, h1, h2', h3⟩ := hF.catGens_get RT.p_lt
        exact ⟨e, he, h1, by rw [h2']; exact RT.p_src, by rw [h3]; exact RT.p_tgt⟩
  have hgen : ∀ r ∈ oRowsAt pf c T.nl, catSlot s₀ (RT.img r) ∈ (ordShapeAt pf RT hF hk rin).catGens.map fun e => e.2.2 :=
    fun r hr => by
      obtain ⟨e, he, h1, -⟩ := hF.catGens_get (RT.img_lt r hr)
      exact List.mem_map.2 ⟨e, he, h1⟩
  have hgc : catSlot s₀ RT.cupG ∈ (ordShapeAt pf RT hF hk rin).catGens.map fun e => e.2.2 := by
    obtain ⟨e, he, h1, -⟩ := hF.catGens_get RT.cup_lt
    exact List.mem_map.2 ⟨e, he, h1⟩
  have hbas : basisOK (ordShapeAt pf RT hF hk rin).view (ordLayAt pf RT s₀) = true := by
    unfold ordShapeAt ordTlAt
    rw [ordTail_basis_eqAt]
    exact Shape.basisOK_bool_extend s₀ _ _ rfl
  have hblk : blkOK (ordShapeAt pf RT hF hk rin) (ordLayAt pf RT s₀) = true := by
    refine hF.blkOK_extend hk (fun y hy => ?_) (by simpa [ordLayAt, ordLayoutAt] using h2) fun e he => hmem ?_
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      simpa using hlen b (List.mem_range.1 hb)
    · rcases List.mem_append.1 he with he | he
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))
      · exact List.mem_append_left _ (List.mem_append_right _ he)
  refine rowsValidAt_ordLayoutAt pf (ordIdxOfAt pf s₀ T RT.codeA) T RT.codeA _ _ _ hm hpal hlit RT.codeA_pos
    (by rw [show (ordShapeAt pf RT hF hk rin).dims = s₀.dims from rfl, hF.dims]; exact RT.codeA_le) hgen hgc hcat
    hbas hblk (fun e he => hmem ?_) (fun e he => hmem ?_) (fun e he => hmem ?_)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  · rw [show (ordShapeAt pf RT hF hk rin).view = (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).fillUniv.view
      from rfl, encReq_extend_congr s₀ (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) []] at he
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  · rw [show ordShapeAt pf RT hF hk rin = (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).fillUniv from rfl,
      ordIds_extend_congrAt pf c s₀ (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) []] at he
    exact List.mem_append_right _ he

/-! ### The slots of the completed certificate -/

/-- The ordinary declared slots are nonempty. -/
theorem ordDecl_ne_nilAt (c : SheetCode) (L : List ℝ) (J : FM) : ordDeclAt pf c L J ≠ [] := by
  simp [ordDeclAt, jSlotsAt]

/-- No ordinary declared slot is empty. -/
theorem ordDecl_entry_neAt {c : SheetCode} [NeZero (nCls c)] {L : List ℝ} {J : FM} :
    ∀ x ∈ ordDeclAt pf c L J, x.entry ≠ (0, 0, none) := by
  intro x hx
  simp only [ordDeclAt, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact palSlots_entry_neAt pf x hx
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    simp [DSlot.entry]
  · have hq := qOf_posAt pf c
    simp only [jSlotsAt, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [DSlot.entry] <;> omega

/-- **The decoded input of a leaf**: the encoding of its word applied to its literal column. -/
def ordRinAt (b : ℕ) : FM :=
  fmul (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) (qOfAt pf c ^ T.len b) 1
    (encV G R D hz (fun _ => RT.jA) (fun _ => qOfAt pf c) (List.replicate (T.len b) RT.codeA))
    (leafValAt pf c L (T.len b) (T.lit b))

/-- `ordRinAt` at the period of the procedure. -/
abbrev ordRin := @ordRinAt codePeriod

variable [NeZero (nCls c)]

local notation "SS" => ordShapeAt pf RT hF hk rin
local notation "AA" => s₀.extendA A₀ (ordTlAt pf RT hF hk rin)

/-- The ordinary declared slots are stored at the start of the ordinary shape. -/
theorem slotsAt_decl_shapeAt : (SS).SlotsAt AA 0 (ordDeclAt pf c L T.J) :=
  (hF.slotsAt_decl.extend (slotsAt_length_le hF.slotsAt_decl (ordDecl_ne_nilAt pf c L T.J) (ordDecl_entry_neAt pf)) _ _).fillUniv

/-- The slot facts of the completed certificate at a list `ds` sitting at `r`. -/
theorem slotsAt_shape_tailAt {r : ℕ} {ds : List DSlot}
    (h : (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).SlotsAt AA r ds) : (SS).SlotsAt AA r ds := h

/-- The slot of leaf `b` has size `q^len × 1` and holds its leaf value. -/
theorem leaf_slot_factsAt {b : ℕ} (hb : b < T.nl) :
    (SS).rows (s₀.mats.length + s₀.kdim + 2 + b) = qOfAt pf c ^ T.len b ∧
      (SS).cols (s₀.mats.length + s₀.kdim + 2 + b) = 1 ∧
      (SS).mat AA (s₀.mats.length + s₀.kdim + 2 + b) = leafValAt pf c L (T.len b) (T.lit b) := by
  have hl := slotsAt_shape_tailAt pf RT hF hk rin (slotsAt_ordTail_leavesAt pf T (ordExtraAt pf RT hF hk rin))
  have hb' : b < (leafLitSlotsAt pf T).length := by rw [length_leafLitSlotsAt]; exact hb
  have e : (leafLitSlotsAt pf T)[b] = litSlot L (qOfAt pf c ^ T.len b) 1 (T.lit b) := by simp [leafLitSlotsAt]
  refine ⟨?_, ?_, ?_⟩
  · rw [hl.rows hb', e]; rfl
  · rw [hl.cols hb', e]; rfl
  · rw [hl.mat hb' (by rw [e]; exact boxed_litVal _ _ _ _), e]; rfl

/-- The slot of the coefficient of a row has the sizes of its row and leaf and holds its
    coefficient. -/
theorem coef_slot_factsAt {r : ORow} {i : ℕ} (hri : (r, i) ∈ (oRowsAt pf c T.nl).zipIdx) :
    (SS).rows (s₀.mats.length + s₀.kdim + 2 + T.nl + i) = qOfAt pf c ^ rowLen T.len r ∧
      (SS).cols (s₀.mats.length + s₀.kdim + 2 + T.nl + i) = qOfAt pf c ^ T.len (T.leaf r) ∧
      (SS).mat AA (s₀.mats.length + s₀.kdim + 2 + T.nl + i) = T.coef r := by
  have hl := slotsAt_shape_tailAt pf RT hF hk rin (slotsAt_ordTail_coefsAt pf T (ordExtraAt pf RT hF hk rin))
  obtain ⟨hi, hri'⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hri)
  have hi' : i < (coefSlotsAt pf T).length := by rw [length_coefSlotsAt]; exact hi
  have e : (coefSlotsAt pf T)[i] = (qOfAt pf c ^ rowLen T.len r, qOfAt pf c ^ T.len (T.leaf r), none, T.coef r) := by
    simp [coefSlotsAt, hri']
  refine ⟨?_, ?_, ?_⟩
  · rw [hl.rows hi', e]
  · rw [hl.cols hi', e]
  · rw [hl.mat hi' (by rw [e]; exact T.coef_boxed r (mem_oRows_of_zipIdxAt pf T hri)), e]

/-- **The rows hold at the completed certificate** (the row tests). -/
theorem idOK_rowReq_shapeAt : ∀ e ∈ rowReq (ordLayAt pf RT s₀), (SS).IdOK AA e := by
  intro e he
  obtain ⟨r, hr, i, hri, rfl⟩ := rowReq_ordLayout_memAt pf (ordIdxOfAt pf s₀ T RT.codeA) T RT.codeA _ _ _ he
  exact idOK_rowAt pf T (slotsAt_decl_shapeAt pf RT hF hk rin) (us := (ordIdxOfAt pf s₀ T RT.codeA).leaf)
    (fun b hb => leaf_slot_factsAt pf RT hF hk rin hb) hr (coef_slot_factsAt pf RT hF hk rin hri)

/-! ### The encodings at the completed certificate -/

/-- The ordinary shape is a realized shape. -/
theorem realShape_shapeAt : RealShape G R D hz (SS) (AA) := hF.real_shape _ _

/-- The ordinary shape has the action sizes at every letter code. -/
theorem actSz_shapeAt {cc : ℕ} (hc : cc ≤ s₀.dims.length) : RowsEnc.ActSz (SS) cc := hF.actSz_extend _ _ hc

/-- The `η` slot of the ordinary supply has `kdim` rows and one column, and holds the vector `η` of
    the reference. -/
theorem eta_factsAt : (SS).rows (ordIdxOfAt pf s₀ T RT.codeA).eta = (SS).kdim ∧
    (SS).cols (ordIdxOfAt pf s₀ T RT.codeA).eta = 1 ∧ (SS).mat (AA) (ordIdxOfAt pf s₀ T RT.codeA).eta = etaV F := by
  have hl := slotsAt_shape_tailAt pf RT hF hk rin (slotsAt_ordTail_etaAt pf T (ordExtraAt pf RT hF hk rin))
  have h0 : 0 < [etaSlot s₀.kdim (s₀.trL A₀)].length := by simp
  have hr := hl.rows h0
  have hc := hl.cols h0
  have hm := hl.mat h0 (boxed_etaSlot _ _)
  rw [Nat.add_zero] at hr hc hm
  refine ⟨hr, hc, ?_⟩
  show (SS).mat (AA) (s₀.mats.length + s₀.kdim) = etaV F
  rw [hm]
  funext i j
  simp only [etaSlot, List.getElem_singleton, etaV]
  by_cases h : i < s₀.kdim ∧ j = 0
  · have hi : i < F.k := by rw [← hF.kdim]; exact h.1
    obtain ⟨h1, rfl⟩ := h
    simp only [h1, hi, and_self, ↓reduceIte, ↓reduceDIte]
    rw [← hF.trL_extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) i]
    exact (realShape_shapeAt pf RT hF hk rin).trL_eq h1
  · have h' : ¬ (i < F.k ∧ j = 0) := fun h' => h ⟨by rw [hF.kdim]; exact h'.1, h'.2⟩
    simp only [h, h', ↓reduceIte, ↓reduceDIte]

/-- `eta_factsAt` at the period of the procedure. -/
theorem eta_facts {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F} {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts} {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ} {T : OrdLitTable c L} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} (RT : OrdRealTable G R D hz T Gs) {s₀ : Shape} {A₀ : ℕ → FM} (hF : SkelFacts G R D hz prm bnd (ordDecl c L T.J) Gs s₀ A₀) (hk : 0 < F.k) (rin : ℕ → FM) [NeZero (nCls c)] : ((ordShape RT hF hk rin)).rows (ordIdxOf s₀ T RT.codeA).eta = ((ordShape RT hF hk rin)).kdim ∧
    ((ordShape RT hF hk rin)).cols (ordIdxOf s₀ T RT.codeA).eta = 1 ∧ ((ordShape RT hF hk rin)).mat ((s₀.extendA A₀ (ordTl RT hF hk rin))) (ordIdxOf s₀ T RT.codeA).eta = etaV F :=
  eta_factsAt codePeriod (C := C) (d := d) (K := K) (F := F) (G := G) (κ := κ) (R := R) (D := D) (z := z) (hz := hz) (prm := prm) (bnd := bnd) (c := c) (L := L) (T := T) (Gs := Gs) (RT := RT) (s₀ := s₀) (A₀ := A₀) (hF := hF) (hk := hk) (rin := rin)

/-- The encoding slot of the carrier has size `dim × q` and holds the encoding isometry. -/
theorem jA_factsAt : (SS).rows (ordIdxOfAt pf s₀ T RT.codeA).jA = (SS).cdim RT.codeA ∧
    (SS).cols (ordIdxOfAt pf s₀ T RT.codeA).jA = qOfAt pf c ∧ (SS).mat (AA) (ordIdxOfAt pf s₀ T RT.codeA).jA = RT.jA := by
  have hl := slotsAt_shape_tailAt pf RT hF hk rin (slotsAt_ordTail_jAAt pf T (ordExtraAt pf RT hF hk rin))
  have h0 : 0 < [((s₀.cdim RT.codeA, qOfAt pf c, none, RT.jA) : DSlot)].length := by simp
  have hcd : (SS).cdim RT.codeA = s₀.cdim RT.codeA := rfl
  have hfsz : fsz G R D hz [RT.codeA] = s₀.cdim RT.codeA := by
    rw [← hcd, (realShape_shapeAt pf RT hF hk rin).cdim_eq]
    simp [szL]
  have hr := hl.rows h0
  have hc := hl.cols h0
  have hm := hl.mat h0 (by simpa [hfsz] using RT.jA_boxed)
  rw [Nat.add_zero] at hr hc hm
  exact ⟨hr.trans hcd.symm, hc, hm⟩

/-- The encoding index of the carrier in the ordinary layout is its encoding slot. -/
theorem jOf_ordLayAt : jOf (ordLayAt pf RT s₀).1.2.2.2.2 RT.codeA = (ordIdxOfAt pf s₀ T RT.codeA).jA := by
  simp [jOf, ordLayAt, ordLayoutAt]

/-- **The encoding tokens of a word of `A` evaluate to its encoding** at the completed certificate. -/
theorem enc_evAt {cs : List ℕ} (hcs : ∀ x ∈ cs, x = RT.codeA) :
    Ev ((SS).mat (AA)) (SS).rows (SS).cols (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 cs).1.1
      ((SS).csz (olc cs), (cs.map fun _ => qOfAt pf c).prod,
        encV G R D hz (fun _ => RT.jA) (fun _ => qOfAt pf c) cs) := by
  obtain ⟨hjr, hjc, hjm⟩ := jA_factsAt pf RT hF hk rin
  have hle : RT.codeA ≤ (SS).dims.length := by
    rw [show (SS).dims = s₀.dims from rfl, hF.dims]; exact RT.codeA_le
  refine ((realShape_shapeAt pf RT hF hk rin).encOf_ev hk (actSz_shapeAt pf RT hF hk rin (Nat.zero_le _))
    (eta_factsAt pf RT hF hk rin) fun x hx => ?_).1
  obtain rfl := hcs x hx
  rw [jOf_ordLayAt]
  exact ⟨RT.codeA_pos, hle, actSz_shapeAt pf RT hF hk rin hle, hjr, hjc, hjm⟩

/-- The target code list of every generator is nonempty. -/
theorem gTgt_ne {Gs' : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} (j : ℕ) :
    gTgt G R D z Gs' j ≠ [] := by
  simp [gTgt, gcodes, leaves_ne]

/-- The source code list of every generator is nonempty. -/
theorem gSrc_ne {Gs' : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} (j : ℕ) :
    gSrc G R D z Gs' j ≠ [] := by
  simp [gSrc, gcodes, leaves_ne]

/-- The code size in the ordinary shape is the flat size. -/
theorem csz_shapeAt (l : List ℕ) : (SS).csz l = fsz G R D hz l := (realShape_shapeAt pf RT hF hk rin).csz_eq l

/-- **The slot of a listed generator at the completed certificate** has the sizes of its words and holds its
reading. -/
theorem catSlot_factsAt {j : ℕ} (hj : j < Gs.length) :
    (SS).rows (catSlot s₀ j) = fsz G R D hz (olc (gTgt G R D z Gs j)) ∧
      (SS).cols (catSlot s₀ j) = fsz G R D hz (olc (gSrc G R D z Gs j)) ∧
      (SS).mat (AA) (catSlot s₀ j) = gRead G R D hz Gs j := by
  obtain ⟨hlt, hr, hc, hm⟩ := hF.catRead j hj
  have hget : Gs.getD j ⟨.empty, .empty, 0⟩ = Gs[j] := List.getD_eq_getElem _ _ hj
  have e1 : (SS).rows (catSlot s₀ j) = s₀.rows (catSlot s₀ j) :=
    Shape.rows_extend_lt s₀ (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) hlt
  have e2 : (SS).cols (catSlot s₀ j) = s₀.cols (catSlot s₀ j) :=
    Shape.cols_extend_lt s₀ (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) hlt
  have e3 : (SS).mat (AA) (catSlot s₀ j) = s₀.mat A₀ (catSlot s₀ j) :=
    Shape.mat_extend_lt s₀ (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) A₀ hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, catSlot, hr, Cols.olc_of_ne (gTgt_ne j), gTgt, hget,
      ← csz_shapeAt pf RT hF hk rin]
    rfl
  · rw [e2, catSlot, hc, Cols.olc_of_ne (gSrc_ne j), gSrc, hget, ← csz_shapeAt pf RT hF hk rin]
    rfl
  · rw [e3, catSlot, hm, gRead, hget]

/-- **The intertwining identities of an image hold at the completed certificate** (Rows (I)) when the reading of
its generator intertwines the encodings of its words with its literal matrix. -/
theorem idOK_intw_imageAt {j t : ℕ} {X Y : List ℕ} {B : FM} (hj : j < Gs.length)
    (hX : ∀ x ∈ X, x = RT.codeA) (hY : ∀ y ∈ Y, y = RT.codeA)
    (hsrc : olc (gSrc G R D z Gs j) = olc X) (htgt : olc (gTgt G R D z Gs j) = olc Y)
    (ht : (SS).rows t = (Y.map fun _ => qOfAt pf c).prod ∧ (SS).cols t = (X.map fun _ => qOfAt pf c).prod ∧
      (SS).mat (AA) t = B)
    (h1 : fmul (fsz G R D hz (olc Y)) (fsz G R D hz (olc X)) (X.map fun _ => qOfAt pf c).prod (gRead G R D hz Gs j)
        (encV G R D hz (fun _ => RT.jA) (fun _ => qOfAt pf c) X) =
      fmul (fsz G R D hz (olc Y)) (Y.map fun _ => qOfAt pf c).prod (X.map fun _ => qOfAt pf c).prod
        (encV G R D hz (fun _ => RT.jA) (fun _ => qOfAt pf c) Y) B)
    (h2 : fmul (fsz G R D hz (olc X)) (fsz G R D hz (olc Y)) (Y.map fun _ => qOfAt pf c).prod
        (fadj (fsz G R D hz (olc Y)) (fsz G R D hz (olc X)) (gRead G R D hz Gs j))
        (encV G R D hz (fun _ => RT.jA) (fun _ => qOfAt pf c) Y) =
      fmul (fsz G R D hz (olc X)) (X.map fun _ => qOfAt pf c).prod (Y.map fun _ => qOfAt pf c).prod
        (encV G R D hz (fun _ => RT.jA) (fun _ => qOfAt pf c) X)
        (fadj (Y.map fun _ => qOfAt pf c).prod (X.map fun _ => qOfAt pf c).prod B)) :
    (SS).IdOK (AA) ([(0, catSlot s₀ j, 0)] ++
        (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 X).1.1 ++ [(2, 0, 0)],
        (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 Y).1.1 ++ [(0, t, 0), (2, 0, 0)]) ∧
      (SS).IdOK (AA) ([(0, catSlot s₀ j, 0), (4, 0, 0)] ++
        (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 Y).1.1 ++ [(2, 0, 0)],
        (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 X).1.1 ++ [(0, t, 0), (4, 0, 0), (2, 0, 0)]) := by
  obtain ⟨hgr, hgc, hgm⟩ := catSlot_factsAt pf RT hF hk rin hj
  obtain ⟨htr, htc, htm⟩ := ht
  have EX := enc_evAt pf RT hF hk rin hX
  have EY := enc_evAt pf RT hF hk rin hY
  rw [csz_shapeAt pf RT hF hk rin] at EX EY
  refine Shape.idOK_intw EX EY ⟨by rw [hgr, htgt], by rw [hgc, hsrc]⟩ ⟨htr, htc⟩ ?_ ?_
  · rw [hgm, htm]; exact h1
  · rw [hgm, htm]; exact h2

/-- The product of `m` copies of `q` is `q^m`. -/
theorem prod_map_replicate (m a q : ℕ) : ((List.replicate m a).map fun _ => q).prod = q ^ m := by
  simp [List.map_replicate, List.prod_replicate]

/-- **The intertwining identities of every image hold at the completed certificate** (Rows (I)). -/
theorem idOK_intwReq_shapeAt : ∀ e ∈ intwReq (SS).view (ordLayAt pf RT s₀), (SS).IdOK (AA) e := by
  intro e he
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
  have hdecl := slotsAt_decl_shapeAt pf RT hF hk rin
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 hg
    have hr := mem_oRows_of_zipIdxAt pf T hri
    obtain ⟨hcr, hcc, hcm⟩ := coef_slot_factsAt pf RT hF hk rin hri
    obtain ⟨h1, h2⟩ := idOK_intw_imageAt pf RT hF hk rin (RT.img_lt r hr)
      (X := List.replicate (T.len (T.leaf r)) RT.codeA) (Y := rowCodes RT.codeA T.len r) (B := T.coef r)
      (fun x hx => List.eq_of_mem_replicate hx) (fun y hy => List.eq_of_mem_replicate hy) (RT.img_src r hr)
      (RT.img_tgt r hr) ⟨by rw [hcr, prod_map_replicate], by rw [hcc, prod_map_replicate], hcm⟩
      (by rw [prod_map_replicate, prod_map_replicate]; exact RT.intw r hr)
      (by rw [prod_map_replicate, prod_map_replicate]; exact RT.intw' r hr)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · obtain ⟨hpr, hpc, hpm⟩ := palSlot_sizesAt pf hdecl (show 12 < npAt pf c by unfold npAt; omega)
      obtain ⟨h1, h2⟩ := idOK_intw_imageAt pf RT hF hk rin RT.cup_lt (X := []) (Y := [RT.codeA, RT.codeA])
        (B := palValAt pf c L 12) (by simp) (by simp) RT.cup_src RT.cup_tgt
        ⟨by rw [hpr, palState_twelveAt]; simp, by rw [hpc]; simp, hpm⟩
        (by simpa [olc] using RT.cup_intw) (by simpa [olc] using RT.cup_intw')
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact h1
      · exact h2
    · obtain ⟨hpr, hpc, hpm⟩ := pSlot_sizesAt pf hdecl
      obtain ⟨h1, h2⟩ := idOK_intw_imageAt pf RT hF hk rin RT.p_lt (X := [RT.codeA, RT.codeA])
        (Y := [RT.codeA, RT.codeA]) (B := fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J
          (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J)) (by simp) (by simp) RT.p_src RT.p_tgt
        ⟨by rw [hpr]; simp, by rw [hpc]; simp, hpm⟩
        (by simpa [olc] using RT.p_intw) (by simpa [olc] using RT.p_intw')
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact h1
      · exact h2

/-! ### The tests, blocks, sizes and identities of the decoding at the completed certificate -/

/-- The column slot index of leaf `b` is the offset after the fixed slots and the columns of the
    earlier leaves. -/
theorem rIn_ordIdxOfAt (b : ℕ) : (ordIdxOfAt pf s₀ T RT.codeA).rIn b = s₀.mats.length + s₀.kdim + 2 + T.nl +
    (oRowsAt pf c T.nl).length + (decSlots (qOfAt pf c * qOfAt pf c) (s₀.csz (s₀.gl' (s₀.canonG [RT.codeA, RT.codeA]))) RT.dec
      (hF.blkList hk basis_ok₀ [RT.codeA, RT.codeA])).length +
    ((List.range b).map fun b' => (colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b') RT.codeA))))
      (rin b') (hF.blkList hk basis_ok₀ (List.replicate (T.len b') RT.codeA))).length).sum := by
  have e : ∀ b', (colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b') RT.codeA)))) (rin b')
      (hF.blkList hk basis_ok₀ (List.replicate (T.len b') RT.codeA))).length = 1 + (ordIdxOfAt pf s₀ T RT.codeA).nb b' := by
    intro b'
    simp [colSlots, SkelFacts.blkList, ordIdxOfAt, Nat.add_comm]
  have e2 : (decSlots (qOfAt pf c * qOfAt pf c) (s₀.csz (s₀.gl' (s₀.canonG [RT.codeA, RT.codeA]))) RT.dec
      (hF.blkList hk basis_ok₀ [RT.codeA, RT.codeA])).length = 1 + (ordIdxOfAt pf s₀ T RT.codeA).nbD := by
    simp [decSlots, SkelFacts.blkList, ordIdxOfAt, Nat.add_comm]
  rw [e2]
  simp only [e]
  rfl

/-- The column slots of every leaf are stored at their index in the extended skeleton. -/
theorem slotsAt_ext_colAt {b : ℕ} (hb : b < T.nl) :
    (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).SlotsAt (AA) ((ordIdxOfAt pf s₀ T RT.codeA).rIn b)
      (colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b) RT.codeA)))) (rin b)
        (hF.blkList hk basis_ok₀ (List.replicate (T.len b) RT.codeA))) := by
  rw [rIn_ordIdxOfAt pf RT hF hk rin b]
  exact slotsAt_ordTail_colAt pf T (ordExtraAt pf RT hF hk rin) hb

/-- The column slots of every leaf are stored at their index in the ordinary shape. -/
theorem slotsAt_shape_colAt {b : ℕ} (hb : b < T.nl) :
    (SS).SlotsAt (AA) ((ordIdxOfAt pf s₀ T RT.codeA).rIn b)
      (colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b) RT.codeA)))) (rin b)
        (hF.blkList hk basis_ok₀ (List.replicate (T.len b) RT.codeA))) :=
  slotsAt_shape_tailAt pf RT hF hk rin (slotsAt_ext_colAt pf RT hF hk rin hb)

/-- **The slot of the decoded input of a leaf** is a column of the size of its word. -/
theorem col_slot_factsAt {b : ℕ} (hb : b < T.nl) :
    (SS).rows ((ordIdxOfAt pf s₀ T RT.codeA).rIn b) = fsz G R D hz (olc (List.replicate (T.len b) RT.codeA)) ∧
      (SS).cols ((ordIdxOfAt pf s₀ T RT.codeA).rIn b) = 1 ∧
      (SS).mat (AA) ((ordIdxOfAt pf s₀ T RT.codeA).rIn b) =
        fbox (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 (rin b) := by
  have hl := slotsAt_shape_colAt pf RT hF hk rin hb
  have h0 : 0 < (colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b) RT.codeA)))) (rin b)
      (hF.blkList hk basis_ok₀ (List.replicate (T.len b) RT.codeA))).length := by simp [colSlots]
  have hr := hl.rows h0
  have hc := hl.cols h0
  have hm := hl.mat h0 (boxed_colSlots _ (List.getElem_mem h0))
  rw [Nat.add_zero] at hr hc hm
  have hle : RT.codeA ≤ s₀.dims.length := by rw [hF.dims]; exact RT.codeA_le
  have hsz : s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b) RT.codeA))) =
      fsz G R D hz (olc (List.replicate (T.len b) RT.codeA)) := by
    rw [gl'_canonG_olc (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hle)]
    exact csz_shapeAt pf RT hF hk rin _
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]; simp [colSlots, hsz]
  · rw [hc]; simp [colSlots]
  · rw [hm]; simp [colSlots, hsz]

/-- **The decoding slot** holds `ℓ` with the columns of the tested word `A A`. -/
theorem dec_slot_factsAt : (SS).rows (ordIdxOfAt pf s₀ T RT.codeA).dec = qOfAt pf c * qOfAt pf c ∧
    (SS).cols (ordIdxOfAt pf s₀ T RT.codeA).dec = fsz G R D hz [RT.codeA, RT.codeA] ∧
    (SS).mat (AA) (ordIdxOfAt pf s₀ T RT.codeA).dec =
      fbox (qOfAt pf c * qOfAt pf c) (fsz G R D hz [RT.codeA, RT.codeA]) RT.dec := by
  have hl := slotsAt_shape_tailAt pf RT hF hk rin (slotsAt_ordTail_decAt pf T (ordExtraAt pf RT hF hk rin))
  have h0 : 0 < (decSlots (qOfAt pf c * qOfAt pf c) (s₀.csz (s₀.gl' (s₀.canonG [RT.codeA, RT.codeA]))) RT.dec
      (hF.blkList hk basis_ok₀ [RT.codeA, RT.codeA])).length := by simp [decSlots]
  have hr := hl.rows h0
  have hc := hl.cols h0
  have hm := hl.mat h0 (boxed_decSlots _ (List.getElem_mem h0))
  rw [Nat.add_zero] at hr hc hm
  have hle : RT.codeA ≤ s₀.dims.length := by rw [hF.dims]; exact RT.codeA_le
  have hsz : s₀.csz (s₀.gl' (s₀.canonG [RT.codeA, RT.codeA])) = fsz G R D hz [RT.codeA, RT.codeA] := by
    rw [gl'_canonG_olc (by simp [hle]), Cols.olc_of_ne (by simp)]
    exact csz_shapeAt pf RT hF hk rin _
  refine ⟨?_, ?_, ?_⟩
  · exact hr.trans (by simp [decSlots])
  · exact hc.trans (by simp [decSlots, hsz])
  · exact hm.trans (by simp [decSlots, hsz])

/-- **The decoding identity holds** (Rows (T)): `ℓ` is a left inverse of the encoding of `A A`. -/
theorem idOK_decode_shapeAt : (SS).IdOK (AA)
    ([(0, (ordLayAt pf RT s₀).1.2.1, 0)] ++ (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1
        (ordLayAt pf RT s₀).2.2.1).1.1 ++ [(2, 0, 0)],
      [(1, (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 (ordLayAt pf RT s₀).2.2.1).2.1.2.2, 0)]) := by
  obtain ⟨hdr, hdc, hdm⟩ := dec_slot_factsAt pf RT hF hk rin
  obtain ⟨-, hjc, -⟩ := jA_factsAt pf RT hF hk rin
  have hnc : ncV (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 RT.codeA = qOfAt pf c := by
    show (SS).cols (jOf (ordLayAt pf RT s₀).1.2.2.2.2 RT.codeA) = qOfAt pf c
    rw [jOf_ordLayAt]; exact hjc
  have hm : (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 [RT.codeA, RT.codeA]).2.1.2.2 =
      qOfAt pf c * qOfAt pf c := by
    rw [(encOf_lit _ _ _ _).1]; simp [hnc]
  have EX := enc_evAt pf RT hF hk rin (cs := [RT.codeA, RT.codeA]) (by simp)
  rw [csz_shapeAt pf RT hF hk rin] at EX
  have e2 : ([RT.codeA, RT.codeA].map fun _ => qOfAt pf c).prod = qOfAt pf c * qOfAt pf c := by simp
  rw [e2, Cols.olc_of_ne (by simp)] at EX
  show (SS).IdOK (AA) ([(0, (ordIdxOfAt pf s₀ T RT.codeA).dec, 0)] ++ (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2
    (ordLayAt pf RT s₀).1.1 [RT.codeA, RT.codeA]).1.1 ++ [(2, 0, 0)], [(1, (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2
    (ordLayAt pf RT s₀).1.1 [RT.codeA, RT.codeA]).2.1.2.2, 0)])
  rw [hm]
  refine Shape.idOK_decode EX hdr hdc ?_
  rw [hdm, fmul_fbox_left]
  exact RT.dec_inv

/-- **The decoded input of a leaf is its encoded literal column** (Rows (T)). -/
theorem idOK_leafTest_shapeAt (hrin : ∀ b < T.nl, rin b = ordRinAt pf RT b) {b : ℕ} (hb : b < T.nl) :
    (SS).IdOK (AA) ([(0, (ordIdxOfAt pf s₀ T RT.codeA).rIn b, 0)],
      (encOf (SS).view (ordLayAt pf RT s₀).1.2.2.2.2 (ordLayAt pf RT s₀).1.1 (List.replicate (T.len b) RT.codeA)).1.1 ++
        [(0, (ordIdxOfAt pf s₀ T RT.codeA).leaf b, 0), (2, 0, 0)]) := by
  obtain ⟨hcr, hcc, hcm⟩ := col_slot_factsAt pf RT hF hk rin hb
  obtain ⟨hlr, hlc, hlm⟩ := leaf_slot_factsAt pf RT hF hk rin hb
  have EX := enc_evAt pf RT hF hk rin (cs := List.replicate (T.len b) RT.codeA) fun x hx => List.eq_of_mem_replicate hx
  rw [csz_shapeAt pf RT hF hk rin, prod_map_replicate] at EX
  have EL : Ev ((SS).mat (AA)) (SS).rows (SS).cols [((0 : ℕ), (ordIdxOfAt pf s₀ T RT.codeA).leaf b, (0 : ℕ))]
      (qOfAt pf c ^ T.len b, 1, leafValAt pf c L (T.len b) (T.lit b)) := by
    refine ev_congr (ev_mat _ 0) ?_
    show ((SS).rows (s₀.mats.length + s₀.kdim + 2 + b), (SS).cols (s₀.mats.length + s₀.kdim + 2 + b),
      (SS).mat (AA) (s₀.mats.length + s₀.kdim + 2 + b)) = _
    rw [hlr, hlc, hlm]
  have E := ev_mul EX EL 0 0
  have e : ∀ (l : List MTok) (x y : MTok), l ++ [x] ++ [y] = l ++ [x, y] := fun l x y => by simp
  rw [e] at E
  refine Shape.idOK_slot (F := ordRinAt pf RT b) (ev_congr E ?_) ?_
  · rw [hcr, hcc]; rfl
  · rw [hcm, hcr, hcc, hrin b hb]

/-- **The tests of the decoding hold at the completed certificate** (Rows (T)). -/
theorem idOK_testReq_shapeAt (hrin : ∀ b < T.nl, rin b = ordRinAt pf RT b) :
    ∀ e ∈ testReq (SS).view (ordLayAt pf RT s₀), (SS).IdOK (AA) e := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact idOK_decode_shapeAt pf RT hF hk rin
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact idOK_leafTest_shapeAt pf RT hF hk rin hrin (List.mem_range.1 hb)

/-- The ordinary shape passes the basis check. -/
theorem basisOK_shapeAt : RowsEnc.BasisOK (s := s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin))
    (A := AA) (bas₀ s₀) := by
  unfold ordTlAt
  rw [ordTail_basis_eqAt]
  exact Shape.basisOK_extend s₀ A₀ _ _

/-- **The unit identities hold at the completed certificate** (Rows (U)). -/
theorem idOK_unitReq_shapeAt : ∀ e ∈ unitReq (SS).view (ordLayAt pf RT s₀), (SS).IdOK (AA) e := by
  have hle : RT.codeA ≤ s₀.dims.length := by rw [hF.dims]; exact RT.codeA_le
  refine hF.idOK_unitReq_extend hk (basisOK_shapeAt pf RT hF hk rin)
    (slotsAt_ordTail_etaAt pf T (ordExtraAt pf RT hF hk rin)) fun cc hc => ?_
  have hJ : (ordLayAt pf RT s₀).1.2.2.2.2 = [(RT.codeA, (ordIdxOfAt pf s₀ T RT.codeA).jA)] := rfl
  rw [hJ] at hc
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
  subst hc
  refine ⟨RT.codeA_pos.ne', hle, ?_⟩
  rw [jOf_ordLayAt]
  exact (jA_factsAt pf RT hF hk rin).1

/-- **The size identities hold at the completed certificate.** -/
theorem idOK_sizeReq_shapeAt : ∀ e ∈ sizeReq s₀ (ordLayAt pf RT s₀), (SS).IdOK (AA) e := by
  intro e he
  have he' : e ∈ sizeReq (SS) (ordLayAt pf RT s₀) := by
    rw [ordShapeAt, Shape.extend_fillUniv_eq_withMEQ, sizeReq_withMEQ]; exact he
  refine Shape.idOK_sizeReq (fun i hi => ?_) (fun cc hc => actSz_shapeAt pf RT hF hk rin hc) e he'
  obtain ⟨-, hr, hc⟩ := basisOK_shapeAt pf RT hF hk rin i hi
  exact ⟨hr, hc⟩

/-- **The block identities hold at the completed certificate** (the decoded span). -/
theorem idOK_blkReq_shapeAt : ∀ e ∈ blkReq s₀ (ordLayAt pf RT s₀), (SS).IdOK (AA) e := by
  intro e he
  have he' : e ∈ blkReq (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).fillUniv (ordLayAt pf RT s₀) := by
    rw [Shape.extend_fillUniv_eq_withMEQ, blkReq_withMEQ]; exact he
  have hbas : (ordLayAt pf RT s₀).1.2.2.2.1 = bas₀ s₀ := rfl
  have hcol : ∀ y ∈ (ordLayAt pf RT s₀).2.1, ∃ v, (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).SlotsAt (AA)
      y.2.1 (colSlots (s₀.csz (s₀.gl' (s₀.canonG y.2.2))) v (hF.blkList hk basis_ok₀ y.2.2)) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact ⟨rin b, slotsAt_ext_colAt pf RT hF hk rin (List.mem_range.1 hb)⟩
  have hdec : ∃ m l, (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).SlotsAt (AA) (ordLayAt pf RT s₀).1.2.1
      (decSlots m (s₀.csz (s₀.gl' (s₀.canonG (ordLayAt pf RT s₀).2.2.1))) l
        (hF.blkList hk basis_ok₀ (ordLayAt pf RT s₀).2.2.1)) :=
    ⟨_, _, slotsAt_ordTail_decAt pf T (ordExtraAt pf RT hF hk rin)⟩
  exact hF.idOK_blkReq_extend hk basis_ok₀ (basisOK_shapeAt pf RT hF hk rin) hbas hcol hdec e he'

/-- The unit slot of the ordinary shape holds the traces of the left regular actions. -/
theorem eta_trLAt : ∀ i < (SS).kdim, (SS).mat (AA) (ordIdxOfAt pf s₀ T RT.codeA).eta i 0 = (SS).trL (AA) i := by
  intro i hi
  have hl := slotsAt_shape_tailAt pf RT hF hk rin (slotsAt_ordTail_etaAt pf T (ordExtraAt pf RT hF hk rin))
  have h0 : 0 < [etaSlot s₀.kdim (s₀.trL A₀)].length := by simp
  have hm := hl.mat h0 (boxed_etaSlot _ _)
  rw [Nat.add_zero] at hm
  show (SS).mat (AA) (s₀.mats.length + s₀.kdim) i 0 =
    (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)).fillUniv.trL (AA) i
  rw [hm, hF.trL_extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) i]
  simp [etaSlot, show i < s₀.kdim from hi]

/-- **The identities of the decoding hold at the completed certificate.** -/
theorem idOK_ordIds_shapeAt : ∀ e ∈ ordIdsAt pf c (SS) (ordLayAt pf RT s₀), (SS).IdOK (AA) e := by
  have hle : RT.codeA ≤ s₀.dims.length := by rw [hF.dims]; exact RT.codeA_le
  have hdecl := slotsAt_decl_shapeAt pf RT hF hk rin
  have hkk : 0 < (SS).kdim := by
    show 0 < s₀.kdim
    rw [hF.kdim]; exact hk
  have hAc : (SS).ActionChecks (AA) := (realShape_shapeAt pf RT hF hk rin).actionChecks
  have hb : RowsEnc.BasisOK (s := SS) (A := AA) (ordLayAt pf RT s₀).1.2.2.2.1 := basisOK_shapeAt pf RT hF hk rin
  have h0 := actSz_shapeAt pf RT hF hk rin (Nat.zero_le _)
  have hA := actSz_shapeAt pf RT hF hk rin hle
  obtain ⟨her, hec, -⟩ := eta_factsAt pf RT hF hk rin
  have heta : (SS).rows (ordLayAt pf RT s₀).1.1 = (SS).kdim ∧ (SS).cols (ordLayAt pf RT s₀).1.1 = 1 ∧
      ∀ i < (SS).kdim, (SS).mat (AA) (ordLayAt pf RT s₀).1.1 i 0 = (SS).trL (AA) i :=
    ⟨her, hec, eta_trLAt pf RT hF hk rin⟩
  obtain ⟨hjr, hjc, -⟩ := jA_factsAt pf RT hF hk rin
  have hcA : codeA (ordLayAt pf RT s₀) = RT.codeA := rfl
  have hJ0 : (SS).rows (ordLayAt pf RT s₀).1.1 = (SS).cdim 0 := by rw [Shape.cdim_zero]; exact her
  obtain ⟨hdJ, hdK, hdP, hdE⟩ := idOK_declSizesAt pf hdecl T.J_boxed
  unfold ordIdsAt
  rw [hcA, jOf_ordLayAt]
  refine forall_append_idOK (forall_append_idOK (forall_append_idOK (forall_append_idOK (forall_append_idOK
    (forall_append_idOK (forall_append_idOK (forall_append_idOK ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact Shape.idOK_luId hkk hAc hb h0 h0 (Nat.zero_le _) heta hJ0
    · exact Shape.idOK_ruId hkk hAc hb h0 h0 (Nat.zero_le _) heta hJ0
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Shape.idOK_luId hkk hAc hb h0 hA hle heta hjr
    · exact Shape.idOK_ruId hkk hAc hb h0 hA hle heta hjr
    · exact Shape.idOK_sizeId hjr hjc
    · exact Shape.idOK_of_ev (ev_mat 12 0) (ev_mat 12 0) rfl
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    subst he
    exact Shape.idOK_sizeId her hec
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    obtain ⟨-, hr, hc⟩ := hb i (List.mem_range.1 hi)
    exact Shape.idOK_sizeId hr hc
  · exact idOK_actIds h0
  · exact idOK_actIds hA
  · intro e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hy
    exact Shape.idOK_colId (leaf_slot_factsAt pf RT hF hk rin (List.mem_range.1 hb')).2.1
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hdJ
    · exact hdK
    · exact hdP
    · exact idOK_jIsoIdAt pf hdecl T.J_boxed T.J_iso
    · exact idOK_projIdAt pf hdecl T.J_boxed
  · intro e he
    obtain ⟨kk, hkk', he⟩ := List.mem_flatMap.1 he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hdE kk (List.mem_range.1 hkk')
    · exact idOK_encIdAt pf hdecl T.J_boxed (List.mem_range.1 hkk')

/-- **The further identities hold at the completed certificate.** -/
theorem extra_ordShapeAt (hrin : ∀ b < T.nl, rin b = ordRinAt pf RT b) : (SS).Extra (AA) := by
  rw [Shape.extra_iff_idOK]
  intro e he
  have he' : e ∈ ordExtraAt pf RT hF hk rin := he
  unfold ordExtraAt at he'
  rcases List.mem_cons.1 he' with rfl | he'
  · exact Shape.idOK_headerPair _
  rcases List.mem_append.1 he' with he' | he'
  · rcases List.mem_append.1 he' with he' | he'
    · rcases List.mem_append.1 he' with he' | he'
      · rcases List.mem_append.1 he' with he' | he'
        · exact idOK_rowReq_shapeAt pf RT hF hk rin e he'
        · rw [encReq_extend_congr s₀ (ordTlAt pf RT hF hk rin) [] (ordExtraAt pf RT hF hk rin)] at he'
          rcases List.mem_append.1 he' with he' | he'
          · rcases List.mem_append.1 he' with he' | he'
            · exact idOK_unitReq_shapeAt pf RT hF hk rin e he'
            · exact idOK_intwReq_shapeAt pf RT hF hk rin e he'
          · exact idOK_testReq_shapeAt pf RT hF hk rin hrin e he'
      · exact idOK_blkReq_shapeAt pf RT hF hk rin e he'
    · exact idOK_sizeReq_shapeAt pf RT hF hk rin e he'
  · rw [ordIds_extend_congrAt pf c s₀ (ordTlAt pf RT hF hk rin) [] (ordExtraAt pf RT hF hk rin)] at he'
    exact idOK_ordIds_shapeAt pf RT hF hk rin e he'

/-! ### The appended slots are boxed and have their literal entries -/

/-- Every appended slot of the ordinary shape is boxed. -/
theorem boxed_ordTlAt : ∀ h ∈ ordTlAt pf RT hF hk rin, Boxed h.1 h.2.1 h.2.2.2 := by
  intro h hh
  rcases (mem_ordTailAt pf) T hh with hh | rfl | rfl | hh | hh | hh | ⟨b, -, hh⟩
  · exact boxed_basisSlots _ h hh
  · exact boxed_etaSlot _ _
  · have hcd : (SS).cdim RT.codeA = s₀.cdim RT.codeA := rfl
    have hfsz : fsz G R D hz [RT.codeA] = s₀.cdim RT.codeA := by
      rw [← hcd, (realShape_shapeAt pf RT hF hk rin).cdim_eq]
      simp [szL]
    simpa [hfsz] using RT.jA_boxed
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hh
    exact boxed_litVal _ _ _ _
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hh
    exact T.coef_boxed r hr
  · exact boxed_decSlots h hh
  · exact boxed_colSlots h hh

/-- Every appended slot of the ordinary shape has its literal defined at the values. -/
theorem litsAt_ordTlAt : ∀ h ∈ ordTlAt pf RT hF hk rin, h.LitsAt L := by
  intro h hh
  rcases (mem_ordTailAt pf) T hh with hh | rfl | rfl | hh | hh | hh | ⟨b, -, hh⟩
  · exact litsAt_basisSlots L _ h hh
  · intro lit hl
    cases hl
  · intro lit hl
    cases hl
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    exact litsAt_litSlot (T.lit_good b (List.mem_range.1 hb))
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hh
    intro lit hl
    cases hl
  · exact litsAt_decSlots L h hh
  · exact litsAt_colSlots L h hh

/-- **The literal entries of the completed certificate hold at `L`** when the palette entries are good there. -/
theorem lits_ordShapeAt (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j)) :
    (SS).Lits L (AA) :=
  hF.lits_extend (litsAt_ordDeclAt pf T.J hpal) (litsAt_ordTlAt pf RT hF hk rin) _

/-! ### The linear tests at the readings -/

open SymPlGH.Assembly SymPlGH.Decision.Replica SymPlGH.GHStatement in
/-- **The linear tests of the ordinary branch hold at the readings of the completed certificate** (Section 43) when
the decoded value `ℓ · M · J_{T_a} u_a` of the reading `M` of every map from the word of a leaf to `A A` lies in the
span of the mixed replica readings of the field representatives of the native class tables. -/
theorem repSem_ordShapeAt {q : ℕ} (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet)
    (hFRT : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P)) (hrin : ∀ b < T.nl, rin b = ordRinAt pf RT b)
    (hnat : ∀ b < T.nl, ∀ M, CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M →
      fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz G R D hz [RT.codeA, RT.codeA]) (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRinAt pf RT b)) ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c))
            (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)))
    {more : SheetCode → Shape → RowsLayout → Ids}
    {hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2} :
    RepSem G R D hz (SS) (AA) (rowsTests (ordDataAt pf more hmore) c (SS)) := by
  have ht : rowsTests (ordDataAt pf more hmore) c (SS) =
      testsAtFn (SS) (ordLayAt pf RT s₀) (mixedPairs (nCls c) (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt pf c))) := by
    rw [rowsTests, layout_ordShapeAt]
    rfl
  have hle : RT.codeA ≤ s₀.dims.length := by rw [hF.dims]; exact RT.codeA_le
  rw [ht]
  refine ordinary_repSemAt pf G R D hz P hS hFRT hd (fun e he => ?_) (extra_ordShapeAt pf RT hF hk rin hrin) hF.dims hF.kdim
    (fun cs _ p hp => hF.tokRd_enc_fillUniv (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin) (bas₀ s₀) hk
      (basisOK_shapeAt pf RT hF hk rin) cs p hp) (fun y hy M hM => ?_)
  · have he' : e ∈ blkReq s₀ (ordLayAt pf RT s₀) := by
      rw [ordShapeAt, Shape.extend_fillUniv_eq_withMEQ, blkReq_withMEQ] at he; exact he
    show e ∈ ordExtraAt pf RT hF hk rin
    unfold ordExtraAt
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he')))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have hb' := List.mem_range.1 hb
    have hgX : (SS).gl' ((SS).canonG (List.replicate (T.len b) RT.codeA)) =
        olc (List.replicate (T.len b) RT.codeA) := by
      rw [ordShapeAt, Shape.gl'_canonG_extend_fillUniv]
      exact gl'_canonG_olc (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hle)
    have hgY : (SS).gl' ((SS).canonG [RT.codeA, RT.codeA]) = [RT.codeA, RT.codeA] := by
      rw [ordShapeAt, Shape.gl'_canonG_extend_fillUniv, gl'_canonG_olc (by simp [hle]), Cols.olc_of_ne (by simp)]
    have hM' : CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M := by
      rw [← hgX, ← hgY]
      exact hM
    obtain ⟨hdr, -, hdm⟩ := dec_slot_factsAt pf RT hF hk rin
    obtain ⟨-, -, hcm⟩ := col_slot_factsAt pf RT hF hk rin hb'
    show fmul ((SS).rows (ordIdxOfAt pf s₀ T RT.codeA).dec) ((SS).csz ((SS).gl' ((SS).canonG [RT.codeA, RT.codeA]))) 1
      ((SS).mat (AA) (ordIdxOfAt pf s₀ T RT.codeA).dec) (fmul ((SS).csz ((SS).gl' ((SS).canonG [RT.codeA, RT.codeA])))
        ((SS).csz ((SS).gl' ((SS).canonG (List.replicate (T.len b) RT.codeA)))) 1 M
        ((SS).mat (AA) ((ordIdxOfAt pf s₀ T RT.codeA).rIn b))) ∈ _
    rw [hgX, hgY, hdr, hdm, hcm, csz_shapeAt pf RT hF hk rin, csz_shapeAt pf RT hF hk rin, fmul_fbox_left, fmul_fbox_right,
      hrin b hb']
    exact hnat b hb' M hM'

end Instance

/-! ### The listed data of the ordinary branch at a skeleton -/

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {c : SheetCode} [NeZero (nCls c)] {L : List ℝ} {T : OrdLitTableAt pf c L}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

open SymPlGH.Assembly SymPlGH.Decision.Replica SymPlGH.GHStatement SymPlGH.Decision.Bounded in
/-- **The listed data of the ordinary branch at every skeleton** (Theorems 43.9 and 45.2): from a
literal table and its realized layer whose decoded values at the tested word lie in the native span, the declared
slots and the listed generators within the integers, the completed certificate of every skeleton is valid, has its
literal entries at `L`, satisfies its further identities and passes the linear tests at the readings. -/
theorem skelSupply_ordRowsAt (RT : OrdRealTableAt pf G R D hz T Gs) (hk : 0 < F.k)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c L T.J).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c L T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j))
    {q : ℕ} (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) (hFRT : (EdgeProblem.ordinary P).FRT)
    (hd : Denotes c (.ordinary P))
    (hnat : ∀ b < T.nl, ∀ M, CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M →
      fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz G R D hz [RT.codeA, RT.codeA]) (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRinAt pf RT b)) ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c))
            (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)))
    (hnorm : ∀ (s₀ : Shape) (A₀ : ℕ → FM) (hF : SkelFacts G R D hz prm bnd (ordDeclAt pf c L T.J) Gs s₀ A₀),
      tyNorm (.list Prog.slotT) ((ordTlAt pf RT hF hk (ordRinAt pf RT)).map DSlot.entry) +
        tyNorm (.list Prog.extraT) (ordExtraAt pf RT hF hk (ordRinAt pf RT)) ≤ prm.2.2.2.2.2.2)
    {more : SheetCode → Shape → RowsLayout → Ids}
    {hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2} (hm : more = ordMoreAt pf) :
    SkelSupply G R D hz prm bnd (rowsValid (ordDataAt pf more hmore) c) (rowsTests (ordDataAt pf more hmore) c) (· = L) := by
  refine ⟨ordDeclAt pf c L T.J, Gs, hGs, hcnt, hW, fun s₀ A₀ hF => ?_⟩
  refine ⟨ordTlAt pf RT hF hk (ordRinAt pf RT), ordExtraAt pf RT hF hk (ordRinAt pf RT), boxed_ordTlAt pf RT hF hk _, hnorm s₀ A₀ hF,
    rowsValid_ordShapeAt pf RT hF hk _ hm hlen h2, fun L' hL' => ?_, extra_ordShapeAt pf RT hF hk _ (fun _ _ => rfl),
    repSem_ordShapeAt pf RT hF hk _ P hS hFRT hd (fun _ _ => rfl) hnat⟩
  rw [hL']
  exact lits_ordShapeAt pf RT hF hk _ hpal

end Supply

end SymPlGH.Decision.Compile.Bal.OrdPal
