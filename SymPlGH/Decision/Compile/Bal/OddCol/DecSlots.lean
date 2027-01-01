module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecPrePost
public import SymPlGH.Decision.Compile.Bal.EncComplete

/-!
# The decoding slots of the decoding through the bridges

Section 44 with Section 43, completeness direction: the checks find the two factors of
every decoding entry of a layout at slots holding their values (`decSlot`). At a graded table whose input letters are
the cut letters of its bridges, the values of the factors are given by the maps of the original problem around the
tested block (`GradTab.preMap`, `GradTab.postMap`), the decoding slot and the columns of the layout, and the values of
the blocks of the encodings that the skeleton fixes (`SkelFacts.blkVal`):

* `decIds`: the identities of the slots holding the factors of the decoding entries; they hold (`idOK_decIds`), and
  a factor pushing the value of a listed slot has its decoding slot (`decSlot_some_of_slot`);
* `carrierWord`: the word of carrier letters of a code list;
* `GradTab.decFacL`, `GradTab.decFacR`: the slots of the left and the right factor at a summand of the target or of the
  source of the bent normal form and a block of the encoding of its word;
* `GradTab.decTl`: the slots of all factors, at all columns, end and inner indices with equal irreducible strings,
  summands and blocks.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

attribute [local instance] Bridges.fin

/-! ### The identities of the decoding slots -/

section Ids

open Classical in
/-- **The identities of the decoding slots** at a shape: for every decoding entry of a layout, each of its two
factors and each of the `n` slots after `base` holding the value of the factor, the identity `slot = factor`. -/
def decIds (S : Shape) (A : ℕ → FM) (g : GPart) (lay : Cols.ColsLayout) (base n : ℕ) :
    List (List MTok × List MTok) :=
  (decEntsLay S g lay).flatMap fun e => [e.2.2.1, e.2.2.2].flatMap fun ts =>
    ((List.range n).filter fun j => decide (S.IdOK A ([(0, base + j, 0)], ts))).map
      fun j => ([(0, base + j, 0)], ts)

variable {S : Shape} {A : ℕ → FM} {g : GPart} {lay : Cols.ColsLayout} {base n : ℕ}

/-- **The identities of the decoding slots hold.** -/
theorem idOK_decIds : ∀ e ∈ decIds S A g lay base n, S.IdOK A e := by
  intro e he
  unfold decIds at he
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨-, -, ts, -, j, ⟨-, h⟩, rfl⟩ := he
  exact h

/-- A token list with an identity `slot = tokens` among the further identities has its decoding slot. -/
theorem decSlot_isSome_of_mem {ts : List MTok} {k : ℕ} (h : ([(0, k, 0)], ts) ∈ S.extra) :
    (decSlot S ts).isSome = true := by
  have hi : S.extra.findIdx (slotIdOf ts) < S.extra.length :=
    List.findIdx_lt_length_of_exists ⟨_, h, by simp [slotIdOf]⟩
  unfold decSlot
  simp [hi]

open Classical in
/-- **A factor pushing the value of a listed slot has its decoding slot**: when the identities of the decoding slots
after `base` are further identities of the shape, a factor of a decoding entry pushing the value of one of the slots
`ds` at `base`, with its sizes, has its decoding slot. -/
theorem decSlot_some_of_slot {ds : List DSlot} (hsl : S.SlotsAt A base ds)
    (hex : ∀ e ∈ decIds S A g lay base ds.length, e ∈ S.extra) {e : DecE} (he : e ∈ decEntsLay S g lay)
    {ts : List MTok} (hts : ts = e.2.2.1 ∨ ts = e.2.2.2) {sl : DSlot} (hmem : sl ∈ ds) {M : FM}
    (hbx : sl.2.2.2 = fbox sl.1 sl.2.1 M) (hP : Pushes (S.mat A) S.rows S.cols ts (sl.1, sl.2.1, M)) :
    (decSlot S ts).isSome = true := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  have hb : Boxed ds[j].1 ds[j].2.1 ds[j].2.2.2 := by rw [hbx]; exact boxed_fbox _ _ _
  have hid : S.IdOK A ([(0, base + j, 0)], ts) := by
    refine Shape.idOK_slot (k := base + j) (F := M) ?_ ?_
    · rw [hsl.rows hj, hsl.cols hj]; exact hP
    · rw [hsl.rows hj, hsl.cols hj, hsl.mat hj hb, hbx]
  refine decSlot_isSome_of_mem (k := base + j) (hex ([(0, base + j, 0)], ts) ?_)
  unfold decIds
  refine List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨ts, ?_, List.mem_map.2 ⟨j,
    List.mem_filter.2 ⟨List.mem_range.2 hj, decide_eq_true hid⟩, rfl⟩⟩⟩
  rcases hts with rfl | rfl <;> simp

end Ids

/-! ### The slots of the factors -/

section Slots

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

variable (G R D z) in
/-- **The word of carrier letters of a code list**: the code of the second carrier reads as that carrier and every
other code as the first; the empty list reads as the empty word. -/
def carrierWord (l : List ℕ) : List (Option (Bool ⊕ Empty)) :=
  if l = [] then [none] else l.map fun c => some (.inl (decide (c = (bimDims G R D z).length + 2)))

/-- **A list of carrier codes is read by its word of carrier letters.** -/
theorem carrierWord_codes {l : List ℕ} (hl : ∀ c ∈ l, ∃ x, carrierCode G R D z x = c) :
    (carrierWord G R D z l).map (optCode (carrierCode G R D z)) = olc l := by
  unfold carrierWord olc
  by_cases h : l = []
  · simp [h, optCode]
  · simp only [h, ↓reduceIte, List.map_map]
    refine (List.map_congr_left fun c hc => ?_).trans (List.map_id l)
    obtain ⟨x, rfl⟩ := hl c hc
    rcases x with b | e
    · cases b <;> simp [optCode, carrierCode]
    · exact e.elim

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- The scalars of the summands of the source of the bent normal form. -/
def srcS {es es' : List T.inp.ι} (P : T.AnsPaths es es') (p : (T.ansSrc P).ι) : ℝ :=
  GradAll.noS T.gc T.inp es p.1 * GradAll.pathS T.gc.Rs P.PM p.2

/-- The scalars of the summands of the target of the bent normal form. -/
def tgtS {es es' : List T.inp.ι} (P : T.AnsPaths es es') (p : (T.ansTgt P).ι) : ℝ :=
  GradAll.noS T.gc T.inp es' p.1.1 * GradAll.pathS T.gc.Rs P.PL p.1.2 * GradAll.pvS T.gc.ltr P.PM.last p.2

variable (hz : 𝟙 z = 0) (hci : T.CutIns) {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape}
  {A₀ : ℕ → FM} (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) {tl₀ : List DSlot}
  {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
  (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas)

local notation "FC" => BalData.flatCat (extData G R D hz O)
local notation "XR" => real (gl (extR G R D z O) (extD G R D z O))
local notation "WR" => real (gl (woR G R D z O) (woD G R D z O))

/-- **The value of the left factor** of a decoding entry (the decoded span): the decoding slot `M_ℓ` with `r_ℓ` rows,
the map after the tested block at the weighted summand `v` of the target, and the adjoint of the block `qb` of the
encoding of the word of `v` beside the identities. -/
def decFacLV (rℓ : ℕ) (Mℓ : FM) (ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (q : List T.br.I)
    {es : List T.inp.ι} (P : T.AnsPaths es ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (v : (T.ansTgt P).ι) (qb : BlkD) : FM :=
  let m := (FC).osz (T.br.Db i)
  let n := (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)
  let c := (FC).osz (XR ((T.ansTgt P).P v))
  let r := s₀.csz (blkNl s₀ qb.1 qb.2.1)
  fmul rℓ (m * (c * n)) (m * (r * n))
    (fmul rℓ ((FC).osz (WR (rnest ly))) (m * (c * n)) Mℓ ((FC).read (T.postMap hci ly i k q P v (T.tgtS P v))))
    (fkronI m n c r (fadj r c (hF.blkVal hk hb₀ ((FC).ol (XR ((T.ansTgt P).P v))) qb)))

/-- **The slot of the left factor** of a decoding entry, with its value (`decFacLV`). -/
def decFacL (rℓ : ℕ) (Mℓ : FM) (ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (q : List T.br.I)
    {es : List T.inp.ι} (P : T.AnsPaths es ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (v : (T.ansTgt P).ι) (qb : BlkD) : DSlot :=
  (rℓ, (FC).osz (T.br.Db i) * (s₀.csz (blkNl s₀ qb.1 qb.2.1) *
      (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)), none,
    fbox rℓ ((FC).osz (T.br.Db i) * (s₀.csz (blkNl s₀ qb.1 qb.2.1) *
      (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)))
      (T.decFacLV hz hci hF hk hb₀ rℓ Mℓ ly i k q P v qb))

/-- **The value of the right factor** of a decoding entry (the decoded span): the block `pb` of the encoding of the
word of the weighted summand `u` of the source beside the identities, the map before the tested block at `u`, and the
column `c_v`. -/
def decFacRV (cv : FM) (lx : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p : List T.br.I) {es' : List T.inp.ι}
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc) es')
    (u : (T.ansSrc P).ι) (pb : BlkD) : FM :=
  let m := (FC).osz (T.br.Db i)
  let n := (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)
  let c := (FC).osz (XR ((T.ansSrc P).P u))
  let r := s₀.csz (blkNl s₀ pb.1 pb.2.1)
  fmul (m * (r * n)) (m * (c * n)) 1 (fkronI m n r c (hF.blkVal hk hb₀ ((FC).ol (XR ((T.ansSrc P).P u))) pb))
    (fmul (m * (c * n)) ((FC).osz (WR (rnest lx))) 1 ((FC).read (T.preMap hci lx i k p P u (T.srcS P u))) cv)

/-- **The slot of the right factor** of a decoding entry, with its value (`decFacRV`). -/
def decFacR (cv : FM) (lx : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p : List T.br.I) {es' : List T.inp.ι}
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc) es')
    (u : (T.ansSrc P).ι) (pb : BlkD) : DSlot :=
  ((FC).osz (T.br.Db i) * (s₀.csz (blkNl s₀ pb.1 pb.2.1) *
      (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)), 1, none,
    fbox ((FC).osz (T.br.Db i) * (s₀.csz (blkNl s₀ pb.1 pb.2.1) *
      (FC).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k))) 1
      (T.decFacRV hz hci hF hk hb₀ cv lx i k p P u pb))

/-- **The slots of the factors at a column word and the tested word** with end indices `i`, `k` and inner indices
`p`, `q`: at equal irreducible strings of the first-rule procedure, the left factor at every summand of the target and
block of the encoding of its word, then the right factor at every summand of the source and block of the encoding of
its word. -/
def decTlAt (rℓ : ℕ) (Mℓ cv : FM) (lx ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p q : List T.br.I) :
    List DSlot :=
  if h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
      ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 then
    (Finset.univ : Finset (T.ansTgt (T.ansPaths h)).ι).toList.flatMap (fun v =>
      (encBlocks s₀ bas ((FC).ol (XR ((T.ansTgt (T.ansPaths h)).P v)))).map
        (T.decFacL hz hci hF hk hb₀ rℓ Mℓ ly i k q (T.ansPaths h) v)) ++
    (Finset.univ : Finset (T.ansSrc (T.ansPaths h)).ι).toList.flatMap (fun u =>
      (encBlocks s₀ bas ((FC).ol (XR ((T.ansSrc (T.ansPaths h)).P u)))).map
        (T.decFacR hz hci hF hk hb₀ cv lx i k p (T.ansPaths h) u))
  else []

/-- **The decoding slots** of the columns `cols` (the slots and the codes of the words of the columns) and of the
tested word of codes `yw`, at the decoding slot `M_ℓ` with `r_ℓ` rows and the columns `cv`: the slots of the factors
at every column, pair of end indices and lists of inner indices. -/
def decTl (rℓ : ℕ) (Mℓ : FM) (cv : ℕ → FM) (cols : List (ℕ × List ℕ)) (yw : List ℕ) : List DSlot :=
  cols.flatMap fun y => (Finset.univ : Finset (T.br.I × T.br.I)).toList.flatMap fun ik =>
    (T.idxLists (Cut.flatW (rnest (carrierWord G R D z y.2))).length).flatMap fun p =>
      (T.idxLists (Cut.flatW (rnest (carrierWord G R D z yw))).length).flatMap fun q =>
        T.decTlAt hz hci hF hk hb₀ rℓ Mℓ (cv y.1) (carrierWord G R D z y.2) (carrierWord G R D z yw) ik.1 ik.2 p q

variable {hz hci hF hk hb₀}

/-- **The left factors are decoding slots.** -/
theorem decFacL_mem {rℓ : ℕ} {Mℓ : FM} {cv : ℕ → FM} {cols : List (ℕ × List ℕ)} {yw : List ℕ} {y : ℕ × List ℕ}
    (hy : y ∈ cols) (i k : T.br.I) {p q : List T.br.I}
    (hp : p.length = (Cut.flatW (rnest (carrierWord G R D z y.2))).length - 1)
    (hq : q.length = (Cut.flatW (rnest (carrierWord G R D z yw))).length - 1)
    (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
      ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).map hci.ιc))).map
        (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z yw))) i k q).map hci.ιc))).map
          (FactorsC.cl T.gc.Φ))).2)
    (v : (T.ansTgt (T.ansPaths h)).ι) {qb : BlkD}
    (hqb : qb ∈ encBlocks s₀ bas ((FC).ol (XR ((T.ansTgt (T.ansPaths h)).P v)))) :
    T.decFacL hz hci hF hk hb₀ rℓ Mℓ (carrierWord G R D z yw) i k q (T.ansPaths h) v qb ∈
      T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw := by
  unfold decTl
  refine List.mem_flatMap.2 ⟨y, hy, List.mem_flatMap.2 ⟨(i, k), Finset.mem_toList.2 (Finset.mem_univ _),
    List.mem_flatMap.2 ⟨p, T.mem_idxLists hp, List.mem_flatMap.2 ⟨q, T.mem_idxLists hq, ?_⟩⟩⟩⟩
  unfold decTlAt
  simp only [h, ↓reduceDIte]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ _),
    List.mem_map.2 ⟨qb, hqb, rfl⟩⟩)

/-- **The right factors are decoding slots.** -/
theorem decFacR_mem {rℓ : ℕ} {Mℓ : FM} {cv : ℕ → FM} {cols : List (ℕ × List ℕ)} {yw : List ℕ} {y : ℕ × List ℕ}
    (hy : y ∈ cols) (i k : T.br.I) {p q : List T.br.I}
    (hp : p.length = (Cut.flatW (rnest (carrierWord G R D z y.2))).length - 1)
    (hq : q.length = (Cut.flatW (rnest (carrierWord G R D z yw))).length - 1)
    (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
      ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).map hci.ιc))).map
        (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z yw))) i k q).map hci.ιc))).map
          (FactorsC.cl T.gc.Φ))).2)
    (u : (T.ansSrc (T.ansPaths h)).ι) {pb : BlkD}
    (hpb : pb ∈ encBlocks s₀ bas ((FC).ol (XR ((T.ansSrc (T.ansPaths h)).P u)))) :
    T.decFacR hz hci hF hk hb₀ (cv y.1) (carrierWord G R D z y.2) i k p (T.ansPaths h) u pb ∈
      T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw := by
  unfold decTl
  refine List.mem_flatMap.2 ⟨y, hy, List.mem_flatMap.2 ⟨(i, k), Finset.mem_toList.2 (Finset.mem_univ _),
    List.mem_flatMap.2 ⟨p, T.mem_idxLists hp, List.mem_flatMap.2 ⟨q, T.mem_idxLists hq, ?_⟩⟩⟩⟩
  unfold decTlAt
  simp only [h, ↓reduceDIte]
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨u, Finset.mem_toList.2 (Finset.mem_univ _),
    List.mem_map.2 ⟨pb, hpb, rfl⟩⟩)

end GradTab

end Slots

end SymPlGH.Decision.Compile.Bal.OddCol
