module

public import SymPlGH.Decision.Compile.Bal.OrdPal.RowSupply
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMoreComp
public import SymPlGH.Decision.Compile.Bal.WithMEPrimrec
public import SymPlGH.Decision.Bounded.ExtBound
public import SymPlGH.Decision.Bounded.SkelSize

/-!
# The size of the ordinary extension of a skeleton

See Section 43.

The ordinary certificate at a skeleton (`ordTl`, `ordExtra`) is computed from the skeleton and the data of the
layout and the literal entries of the leaves (`ordExtE`, `ordExtE_eq`), and this computation is computable in the
code, the skeleton and the data (`ordExtE_computable`). The numbers and lengths of the layout are bounded by the
index bound of the skeleton, the number of leaves and their word lengths (`ordLay_tyMax`), so the data have size at
most `ordDataB` (`ordData_size_le`). The size of the ordinary extension is then at most the enumeration bound
`extBound` of the ordinary extension (`ordExt_size_le`), which is computable (`ordExtBound_computable`); with it the
listed data of the branch hold at every skeleton (`skelSupply_ordRows_ext`).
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
open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded
open RowsTok

universe u v

/-! ### The data of the ordinary extension -/

/-- The code type of a layout in row form. -/
abbrev rowsLayT : Ty :=
  .prod (.prod .nat (.prod .nat (.prod (.list Prog.mtokT) (.prod (.list .nat) (.list (.prod .nat .nat))))))
    (.prod (.list (.prod .nat (.prod .nat (.list .nat)))) (.prod (.list .nat) (.prod (.list .nat)
      (.prod (.list (.prod .nat (.prod .nat (.prod (.list .nat) (.list .nat)))))
        (.list (.prod (.list Prog.mtokT) (.list (.prod .nat .nat))))))))

example : rowsLayT.denote = RowsLayout := rfl

/-- The code type of the data of the ordinary extension: the layout and the literal entries of the leaves. -/
abbrev ordDataT : Ty := .prod rowsLayT (.list (.list (.list Prog.numT)))

/-- **The entries of the appended slots of an ordinary certificate** from the skeleton, the layout and the literal
entries of the leaves. -/
def ordTlEAt (c : SheetCode) (s : Shape) (lay : RowsLayout) (lits : List (List (List NumC))) :
    List (ℕ × ℕ × Option (List (List NumC))) :=
  (List.range s.kdim).map (fun i => (s.kdim, 1, some (unitCol s.kdim i))) ++ [(s.kdim, 1, none)] ++
    [(s.cdim (codeA lay), qOfAt pf c, none)] ++
    lay.2.1.zipIdx.map (fun p => (qOfAt pf c ^ p.1.2.2.length, 1, some (lits.getD p.2 []))) ++
    (lay.2.2.2.2.1.take lay.2.2.2.1.length).map (fun g => (qOfAt pf c ^ g.2.2.2.length, qOfAt pf c ^ g.2.2.1.length, none)) ++
    ((qOfAt pf c * qOfAt pf c, s.csz (s.gl' (s.canonG lay.2.2.1)), none) ::
      (encBlocks s lay.1.2.2.2.1 lay.2.2.1).map fun p => (qOfAt pf c * qOfAt pf c, s.csz (blkNl s p.1 p.2.1), none)) ++
    lay.2.1.flatMap fun y => (s.csz (s.gl' (s.canonG y.2.2)), 1, none) ::
      (encBlocks s lay.1.2.2.2.1 y.2.2).map fun p => (s.csz (blkNl s p.1 p.2.1), 1, none)

/-- `ordTlEAt` at the period of the procedure. -/
abbrev ordTlE := @ordTlEAt codePeriod

/-- **The further identities of an ordinary certificate** from the skeleton, the layout and the entries of the
appended slots. -/
def ordExtraEAt (c : SheetCode) (s : Shape) (lay : RowsLayout) (m : List (ℕ × ℕ × Option (List (List NumC)))) : Ids :=
  headerPair (Encodable.encode lay) :: (rowReq lay ++ encReq (s.withME (s.mats ++ m) []).view lay ++
    blkReq s lay ++ sizeReq s lay ++ ordMoreAt pf c (s.withME (s.mats ++ m) []) lay)

/-- `ordExtraEAt` at the period of the procedure. -/
abbrev ordExtraE := @ordExtraEAt codePeriod

/-- **The ordinary extension**: the entries of the appended slots and the further identities. -/
def ordExtEAt (c : SheetCode) (s : Shape) (x : ordDataT.denote) : List (ℕ × ℕ × Option (List (List NumC))) × Ids :=
  (ordTlEAt pf c s x.1 x.2, ordExtraEAt pf c s x.1 (ordTlEAt pf c s x.1 x.2))

/-- `ordExtEAt` at the period of the procedure. -/
abbrev ordExtE := @ordExtEAt codePeriod

/-! ### The ordinary extension is computable -/

section Comp

local notation "XT" => SheetCode × Shape × ordDataT.denote

/-- `ordTlE` is computable as a function of the tuple of its arguments. -/
theorem ordTlE_computableAt : Computable fun p : XT => ordTlEAt pf p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hc : Computable fun p : XT => p.1 := Computable.fst
  have hs : Computable fun p : XT => p.2.1 := Computable.fst.comp Computable.snd
  have hl : Computable fun p : XT => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hL : Computable fun p : XT => p.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hq := (qOf_computableAt pf).comp hc
  have hk := Shape.kdim_primrec.to_comp.comp hs
  have hbas := lay_basis.to_comp.comp hl
  have hw := lay_word.to_comp.comp hl
  have hlv := lay_leaves.to_comp.comp hl
  have hnone := Computable.const (α := XT) (none : Option (List (List NumC)))
  -- the basis columns, `η̂` and `j_A`
  have b1 := comp_map (Primrec.list_range.to_comp.comp hk)
    (Computable.pair (hk.comp Computable.fst) (Computable.pair (Computable.const (α := XT × ℕ) 1)
      (Computable.option_some.comp (unitCol_primrec.to_comp.comp (hk.comp Computable.fst) Computable.snd)))).to₂
  have b2 := Computable.list_cons.comp (Computable.pair hk (Computable.pair (Computable.const (α := XT) 1) hnone))
    (Computable.const (α := XT) ([] : List (ℕ × ℕ × Option (List (List NumC)))))
  have b3 := Computable.list_cons.comp (Computable.pair (Shape.cdim_primrec.to_comp.comp hs
      (codeA_primrec.to_comp.comp hl)) (Computable.pair hq hnone))
    (Computable.const (α := XT) ([] : List (ℕ × ℕ × Option (List (List NumC)))))
  -- the leaves
  have b4 := comp_map (comp_zipIdx hlv)
    (Computable.pair (natPow_primrec.to_comp.comp (hq.comp Computable.fst)
      (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.fst.comp Computable.snd)))))
      (Computable.pair (Computable.const (α := XT × ((ℕ × ℕ × List ℕ) × ℕ)) 1) (Computable.option_some.comp
        ((Primrec.list_getD ([] : List (List NumC))).to_comp.comp (hL.comp Computable.fst)
          (Computable.snd.comp Computable.snd))))).to₂
  -- the coefficients
  have b5 := comp_map (Primrec.list_take.to_comp.comp (Primrec.list_length.to_comp.comp
      (lay_coeffs.to_comp.comp hl)) (lay_images.to_comp.comp hl))
    (Computable.pair (natPow_primrec.to_comp.comp (hq.comp Computable.fst)
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp Computable.snd)))))
      (Computable.pair (natPow_primrec.to_comp.comp (hq.comp Computable.fst)
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp
          (Computable.snd.comp Computable.snd)))))
        (Computable.const (α := XT × (ℕ × ℕ × List ℕ × List ℕ)) (none : Option (List (List NumC)))))).to₂
  -- the decoding group
  have hsz := csz_primrec.to_comp.comp (Computable.pair hs (glG_primrec.to_comp.comp (Computable.pair hs hw)))
  have b6 := Computable.list_cons.comp
    (Computable.pair (Primrec.nat_mul.to_comp.comp hq hq) (Computable.pair hsz hnone))
    (comp_map (encBlocks_computable.comp (Computable.pair (Computable.pair hs hbas) hw))
      (Computable.pair (Primrec.nat_mul.to_comp.comp (hq.comp Computable.fst) (hq.comp Computable.fst))
        (Computable.pair (csz_primrec.to_comp.comp (Computable.pair (hs.comp Computable.fst)
          (blkNl_computable.comp (Computable.pair (hs.comp Computable.fst) (Computable.pair
            (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd)))))))
          (Computable.const (α := XT × BlkD) (none : Option (List (List NumC)))))).to₂)
  -- the decoded inputs
  have hy : Computable fun w : XT × (ℕ × ℕ × List ℕ) => w.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hsw : Computable fun w : XT × (ℕ × ℕ × List ℕ) => w.1.2.1 := hs.comp Computable.fst
  have b7 := comp_flatMap hlv
    (Computable.list_cons.comp
      (Computable.pair (csz_primrec.to_comp.comp (Computable.pair hsw (glG_primrec.to_comp.comp
        (Computable.pair hsw hy)))) (Computable.pair (Computable.const (α := XT × (ℕ × ℕ × List ℕ)) 1)
          (Computable.const (α := XT × (ℕ × ℕ × List ℕ)) (none : Option (List (List NumC))))))
      (comp_map (encBlocks_computable.comp (Computable.pair (Computable.pair hsw (hbas.comp Computable.fst)) hy))
        (Computable.pair (csz_primrec.to_comp.comp (Computable.pair (hsw.comp Computable.fst)
          (blkNl_computable.comp (Computable.pair (hsw.comp Computable.fst) (Computable.pair
            (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd)))))))
          (Computable.pair (Computable.const (α := (XT × (ℕ × ℕ × List ℕ)) × BlkD) 1)
            (Computable.const (α := (XT × (ℕ × ℕ × List ℕ)) × BlkD) (none : Option (List (List NumC)))))).to₂)).to₂
  exact (Computable.list_append.comp (Computable.list_append.comp (Computable.list_append.comp
    (Computable.list_append.comp (Computable.list_append.comp (Computable.list_append.comp b1 b2) b3) b4) b5) b6)
    b7).of_eq fun _ => rfl

local notation "YT" => SheetCode × Shape × RowsLayout × List (ℕ × ℕ × Option (List (List NumC)))

/-- `ordExtraE` is computable as a function of the tuple of its arguments. -/
theorem ordExtraE_computableAt : Computable fun p : YT => ordExtraEAt pf p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hc : Computable fun p : YT => p.1 := Computable.fst
  have hs : Computable fun p : YT => p.2.1 := Computable.fst.comp Computable.snd
  have hl : Computable fun p : YT => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hm : Computable fun p : YT => p.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hS1 := Shape.withME_primrec.to_comp.comp (Computable.pair hs (Computable.pair
    (Computable.list_append.comp (Shape.mats_primrec.to_comp.comp hs) hm) (Computable.const (α := YT) ([] : Ids))))
  have hn := Primrec.encode.to_comp.comp hl
  have htok := Computable.list_cons.comp (Computable.pair (Computable.const (α := YT) 1)
    (Computable.pair (Computable.const (α := YT) 0) hn)) (Computable.const (α := YT) ([] : List MTok))
  have hhead := Computable.pair htok htok
  have e1 := rowReq_primrec.to_comp.comp hl
  have e2 := encReq_primrec.to_comp.comp (view_primrec.to_comp.comp hS1) hl
  have e3 := blkReq_computable.comp (Computable.pair hs hl)
  have e4 := sizeReq_primrec.to_comp.comp (Computable.pair hs hl)
  have e5 := (ordMore_computableAt pf).comp (Computable.pair hc (Computable.pair hS1 hl))
  exact (Computable.list_cons.comp hhead (Computable.list_append.comp (Computable.list_append.comp
    (Computable.list_append.comp (Computable.list_append.comp e1 e2) e3) e4) e5)).of_eq fun _ => rfl

/-- **The ordinary extension is computable** in the code, the skeleton and the data. -/
theorem ordExtE_computableAt : Computable fun p : XT => ordExtEAt pf p.1 p.2.1 p.2.2 := by
  have hT := ordTlE_computableAt pf
  have hX := (ordExtraE_computableAt pf).comp (Computable.pair Computable.fst (Computable.pair
    (Computable.fst.comp Computable.snd) (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
      hT)))
  exact (Computable.pair hT hX).of_eq fun _ => rfl

end Comp

/-! ### Rows and layouts -/

/-- The ordinary layout has `1 + nl² + nl + np c + 1` rows. -/
theorem length_oRowsAt (c : SheetCode) (nl : ℕ) : (oRowsAt pf c nl).length = 1 + nl * nl + nl + npAt pf c + 1 := by
  simp [oRowsAt, List.length_flatMap]
  ring

/-- `length_oRowsAt` at the period of the procedure. -/
theorem length_oRows (c : SheetCode) (nl : ℕ) : (oRows c nl).length = 1 + nl * nl + nl + np c + 1 :=
  length_oRowsAt codePeriod (c := c) (nl := nl)

/-- The encoded code list of a sort list has at most twice its length. -/
theorem length_encCodes_le (a : ℕ) : ∀ ss : List Bool, (encCodes a ss).length ≤ 2 * ss.length
  | [] => by simp [encCodes]
  | b :: ss => by
    have ih := length_encCodes_le a ss
    have e : encCodes a (b :: ss) = (if b then [a, a] else [a]) ++ encCodes a ss := rfl
    rw [e, List.length_append, List.length_cons]
    split_ifs <;> simp <;> omega

/-- Every palette slot has at most four sorts. -/
theorem lenI_le (k : ℕ) : lenI k ≤ 4 := by
  have h1 : (srcB (k / 2)).length ≤ 2 := by
    unfold srcB
    split_ifs <;> simp
  have h2 : tgtLen (k / 2) ≤ 2 := by
    unfold tgtLen
    split_ifs <;> omega
  unfold lenI
  omega

/-- **The length of the word of a row** is at most `2 dG + 8` for leaves of at most `dG` letters. -/
theorem rowLen_leAt {c : SheetCode} {nl dG : ℕ} {len : ℕ → ℕ} (hlen : ∀ b < nl, len b ≤ dG) {r : ORow}
    (hr : r ∈ oRowsAt pf c nl) : rowLen len r ≤ 2 * dG + 8 := by
  cases r with
  | empty => simp [rowLen]
  | join a b =>
    obtain ⟨ha, hb⟩ := mem_oRows_joinAt pf hr
    have := hlen a ha
    have := hlen b hb
    simp only [rowLen]
    omega
  | bend a =>
    have := hlen a (mem_oRows_bendAt pf hr)
    simp only [rowLen]
    omega
  | pal k =>
    simp only [rowLen]
    have h1 := length_encCodes_le 0 (palSorts k)
    rw [palSorts_length] at h1
    have := lenI_le k
    omega
  | capX => simp [rowLen]

/-- **The bound of the numbers and list lengths of an ordinary layout** at a skeleton within `B`, for at most `NL`
leaves of at most `dG` letters. -/
def layMaxAt (c : SheetCode) (B dG NL : ℕ) : ℕ :=
  (B + B + 2 + NL + (1 + NL * NL + NL + npAt pf c + 1) + (1 + (B * B * B + 1) ^ dG) +
    NL * (1 + (B * B * B + 1) ^ dG)) + B + qOfAt pf c + 2 * npAt pf c + 2 * dG + 20 + qOfAt pf c ^ 4

/-- `layMaxAt` at the period of the procedure. -/
abbrev layMax := @layMaxAt codePeriod

/-- **The size bound of the data of an ordinary extension**: the layout and the literal entries of at most `NL`
leaves of size at most `LT`. -/
def ordDataBAt (c : SheetCode) (B dG NL LT : ℕ) : ℕ := tyBound rowsLayT (layMaxAt pf c B dG NL) + NL * (LT + 1)

/-- `ordDataBAt` at the period of the procedure. -/
abbrev ordDataB := @ordDataBAt codePeriod

/-! ### The ordinary extension at a skeleton -/

/-- Indexing a mapped range pairs each value with its argument. -/
theorem zipIdx_map_range {β : Type} (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).zipIdx = (List.range n).map fun b => (f b, b) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zipIdx]

/-- Mapping the first components of an indexed list is mapping the list. -/
theorem map_zipIdx_fst {α β : Type} (l : List α) (h : α → β) : (l.zipIdx.map fun p => h p.1) = l.map h := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zipIdx]

section Instance

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ} {T : OrdLitTableAt pf c L}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  (RT : OrdRealTableAt pf G R D hz T Gs) {s₀ : Shape} {A₀ : ℕ → FM}
  (hF : SkelFacts G R D hz prm bnd (ordDeclAt pf c L T.J) Gs s₀ A₀) (hk : 0 < F.k) (rin : ℕ → FM)

/-- The entries of the basis slots are the unit columns. -/
theorem basis_entries (k : ℕ) :
    (basisSlots k).map DSlot.entry = (List.range k).map fun i => (k, 1, some (unitCol k i)) := by
  simp [basisSlots, DSlot.basis, DSlot.entry]

/-- The entries of the leaf slots are the leaf literals with their sizes. -/
theorem leaf_entriesAt : (leafLitSlotsAt pf T).map DSlot.entry =
    (ordLayAt pf RT s₀).2.1.zipIdx.map
      (fun p => (qOfAt pf c ^ p.1.2.2.length, 1, some (((List.range T.nl).map T.lit).getD p.2 []))) := by
  have e : (ordLayAt pf RT s₀).2.1 = (List.range T.nl).map fun b =>
      ((ordIdxOfAt pf s₀ T RT.codeA).leaf b, (ordIdxOfAt pf s₀ T RT.codeA).rIn b, List.replicate (T.len b) RT.codeA) := rfl
  rw [e, zipIdx_map_range]
  simp only [leafLitSlotsAt, List.map_map]
  refine List.map_congr_left fun b hb => ?_
  have hb' := List.mem_range.1 hb
  simp [litSlot, DSlot.entry, List.getElem?_range hb']

/-- The entries of the coefficient slots are their sizes without literal. -/
theorem coef_entriesAt : (coefSlotsAt pf T).map DSlot.entry =
    ((ordLayAt pf RT s₀).2.2.2.2.1.take (ordLayAt pf RT s₀).2.2.2.1.length).map
      (fun g => (qOfAt pf c ^ g.2.2.2.length, qOfAt pf c ^ g.2.2.1.length, none)) := by
  have e1 : (ordLayAt pf RT s₀).2.2.2.1.length = (oRowsAt pf c T.nl).length := by
    show ((List.range (oRowsAt pf c T.nl).length).map (ordIdxOfAt pf s₀ T RT.codeA).coef).length = _
    simp
  have e2 : (ordLayAt pf RT s₀).2.2.2.2.1 = ((oRowsAt pf c T.nl).zipIdx.map fun p =>
      (catSlot s₀ (RT.img p.1), (ordIdxOfAt pf s₀ T RT.codeA).coef p.2, List.replicate (T.len (T.leaf p.1)) RT.codeA,
        rowCodes RT.codeA T.len p.1)) ++
      [(catSlot s₀ RT.cupG, 12, [], [RT.codeA, RT.codeA]), (catSlot s₀ RT.pG, pSlotAt pf c, [RT.codeA, RT.codeA],
        [RT.codeA, RT.codeA])] := rfl
  rw [e1, e2, List.take_left' (by simp), List.map_map]
  rw [show ((fun g : ℕ × ℕ × List ℕ × List ℕ => (qOfAt pf c ^ g.2.2.2.length, qOfAt pf c ^ g.2.2.1.length,
      (none : Option (List (List NumC))))) ∘ fun p : ORow × ℕ => (catSlot s₀ (RT.img p.1),
      (ordIdxOfAt pf s₀ T RT.codeA).coef p.2, List.replicate (T.len (T.leaf p.1)) RT.codeA, rowCodes RT.codeA T.len p.1)) =
      fun p : ORow × ℕ => (qOfAt pf c ^ rowLen T.len p.1, qOfAt pf c ^ T.len (T.leaf p.1), (none : Option (List (List NumC))))
    by funext p; simp [rowCodes]]
  rw [map_zipIdx_fst (oRowsAt pf c T.nl) fun r => (qOfAt pf c ^ rowLen T.len r, qOfAt pf c ^ T.len (T.leaf r),
    (none : Option (List (List NumC))))]
  simp [coefSlotsAt, DSlot.entry]

/-- The entries of the decoding slots are their sizes without literal. -/
theorem dec_entriesAt : (decSlots (qOfAt pf c * qOfAt pf c) (s₀.csz (s₀.gl' (s₀.canonG [RT.codeA, RT.codeA]))) RT.dec
    (hF.blkList hk basis_ok₀ [RT.codeA, RT.codeA])).map DSlot.entry =
    (qOfAt pf c * qOfAt pf c, s₀.csz (s₀.gl' (s₀.canonG (ordLayAt pf RT s₀).2.2.1)), none) ::
      (encBlocks s₀ (ordLayAt pf RT s₀).1.2.2.2.1 (ordLayAt pf RT s₀).2.2.1).map
        fun p => (qOfAt pf c * qOfAt pf c, s₀.csz (blkNl s₀ p.1 p.2.1), none) := by
  have eb : (ordLayAt pf RT s₀).1.2.2.2.1 = bas₀ s₀ := rfl
  have ew : (ordLayAt pf RT s₀).2.2.1 = [RT.codeA, RT.codeA] := rfl
  rw [eb, ew]
  simp only [decSlots, SkelFacts.blkList, List.map_cons, List.map_map]
  rfl

/-- The entries of the column slots are their sizes without literal. -/
theorem col_entriesAt : ((List.range T.nl).flatMap fun b =>
    colSlots (s₀.csz (s₀.gl' (s₀.canonG (List.replicate (T.len b) RT.codeA)))) (rin b)
      (hF.blkList hk basis_ok₀ (List.replicate (T.len b) RT.codeA))).map DSlot.entry =
    (ordLayAt pf RT s₀).2.1.flatMap fun y => (s₀.csz (s₀.gl' (s₀.canonG y.2.2)), 1, none) ::
      (encBlocks s₀ (ordLayAt pf RT s₀).1.2.2.2.1 y.2.2).map fun p => (s₀.csz (blkNl s₀ p.1 p.2.1), 1, none) := by
  have e : (ordLayAt pf RT s₀).2.1 = (List.range T.nl).map fun b =>
      ((ordIdxOfAt pf s₀ T RT.codeA).leaf b, (ordIdxOfAt pf s₀ T RT.codeA).rIn b, List.replicate (T.len b) RT.codeA) := rfl
  have eb : (ordLayAt pf RT s₀).1.2.2.2.1 = bas₀ s₀ := rfl
  rw [e, eb, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun b _ => ?_
  simp [colSlots, SkelFacts.blkList, DSlot.entry]

/-- **The entries of the appended slots of the ordinary certificate** are computed from the skeleton, the layout and
the literal entries of the leaves. -/
theorem ordTl_entriesAt : (ordTlAt pf RT hF hk rin).map DSlot.entry =
    ordTlEAt pf c s₀ (ordLayAt pf RT s₀) ((List.range T.nl).map T.lit) := by
  unfold ordTlAt ordTailAt ordTlEAt
  simp only [List.map_append]
  rw [basis_entries, leaf_entriesAt pf RT, coef_entriesAt pf RT, dec_entriesAt pf RT hF hk, col_entriesAt pf RT hF hk rin]
  rfl

include hF in
/-- The images of the ordinary layout are listed generators of the skeleton between their words. -/
theorem ordLay_catAt : ∀ g ∈ (ordLayAt pf RT s₀).2.2.2.2.1, ∃ e ∈ s₀.catGens, e.2.2 = g.1 ∧ olc e.1 = olc g.2.2.1 ∧
    olc e.2.1 = olc g.2.2.2 := by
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

/-- **The further identities of the ordinary certificate** are computed from the skeleton, the layout and the entries
of the appended slots. -/
theorem ordExtra_eqAt : ordExtraAt pf RT hF hk rin =
    ordExtraEAt pf c s₀ (ordLayAt pf RT s₀) ((ordTlAt pf RT hF hk rin).map DSlot.entry) := by
  unfold ordExtraAt ordExtraEAt
  have henc : encReq (s₀.extend (ordTlAt pf RT hF hk rin) []).fillUniv.view (ordLayAt pf RT s₀) =
      encReq (s₀.withME (s₀.mats ++ (ordTlAt pf RT hF hk rin).map DSlot.entry) []).view (ordLayAt pf RT s₀) :=
    encReq_congr (by rw [Shape.view_fst, Shape.view_fst, Shape.mats_fillUniv, Shape.mats_extend, Shape.mats_withME])
      (by rw [Shape.view_snd3, Shape.view_snd3, Shape.kdim_fillUniv, Shape.actL_fillUniv, Shape.actR_fillUniv,
        Shape.kdim_extend, Shape.actL_extend, Shape.actR_extend]; rfl) _
  have hids : ordIdsAt pf c (s₀.extend (ordTlAt pf RT hF hk rin) []).fillUniv (ordLayAt pf RT s₀) =
      ordMoreAt pf c (s₀.withME (s₀.mats ++ (ordTlAt pf RT hF hk rin).map DSlot.entry) []) (ordLayAt pf RT s₀) := by
    rw [ordIds_congrAt pf c (s' := s₀.withME (s₀.mats ++ (ordTlAt pf RT hF hk rin).map DSlot.entry) [])
      (by rw [Shape.mats_fillUniv, Shape.mats_extend, Shape.mats_withME])
      (by rw [Shape.dims_fillUniv, Shape.dims_extend]; rfl) (by rw [Shape.kdim_fillUniv, Shape.kdim_extend]; rfl)
      (by rw [Shape.actL_fillUniv, Shape.actL_extend]; rfl) (by rw [Shape.actR_fillUniv, Shape.actR_extend]; rfl)]
    have hty : ordTypedAt pf c (s₀.withME (s₀.mats ++ (ordTlAt pf RT hF hk rin).map DSlot.entry) []) (ordLayAt pf RT s₀) = true :=
      ordTyped_ordLayoutAt pf (ordIdxOfAt pf s₀ T RT.codeA) T RT.codeA _ _ _ RT.codeA_pos
        (by show RT.codeA ≤ s₀.dims.length; rw [hF.dims]; exact RT.codeA_le) (ordLay_catAt pf RT hF)
    simp only [ordMoreAt, hty, ↓reduceIte]
  rw [henc, hids]

/-- **The ordinary extension at a skeleton** is computed from the skeleton and the data of the layout and the literal
entries of the leaves. -/
theorem ordExtE_eqAt : ordExtEAt pf c s₀ (ordLayAt pf RT s₀, (List.range T.nl).map T.lit) =
    ((ordTlAt pf RT hF hk rin).map DSlot.entry, ordExtraAt pf RT hF hk rin) := by
  show (ordTlEAt pf c s₀ (ordLayAt pf RT s₀) ((List.range T.nl).map T.lit),
    ordExtraEAt pf c s₀ (ordLayAt pf RT s₀) (ordTlEAt pf c s₀ (ordLayAt pf RT s₀) ((List.range T.nl).map T.lit))) = _
  rw [← ordTl_entriesAt pf RT hF hk rin, ← ordExtra_eqAt pf RT hF hk rin]

/-! ### The size of the data at a skeleton -/

/-- Every token of a nested cup program is one of five tokens. -/
theorem mem_nestTok {q k : ℕ} {t : MTok} : ∀ {n : ℕ}, t ∈ nestTok q k n →
    t = (1, q, 0) ∨ t = (1, 1, 0) ∨ t = (3, 0, 0) ∨ t = (0, k, 0) ∨ t = (2, 0, 0)
  | 0, h => by simp [nestTok] at h; exact Or.inr (Or.inl h)
  | n + 1, h => by
    simp only [nestTok, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact mem_nestTok h
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Every token of the left side of the crossing cap identity is one of eight tokens. -/
theorem mem_capXLhsAt {c : SheetCode} {k : ℕ} {t : MTok} (h : t ∈ capXLhsAt pf c k) :
    t = (1, qOfAt pf c ^ 4, 0) ∨ t = (0, encSlotAt pf c 14, 0) ∨ t = (4, 0, 0) ∨ t = (3, 0, 0) ∨ t = (2, 0, 0) ∨
      t = (1, qOfAt pf c, 0) ∨ t = (1, 1, 0) ∨ t = (0, k, 0) := by
  simp only [capXLhsAt, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with ((rfl | rfl | rfl | rfl) | h) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases mem_nestTok h with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp

/-- The left side of the crossing cap identity has thirty tokens. -/
theorem length_capXLhsAt (c : SheetCode) (k : ℕ) : (capXLhsAt pf c k).length = 30 := by
  simp [capXLhsAt, nestTok]

/-- The column slot index of a leaf is monotone. -/
theorem rIn_mono (I : OrdIdx) {b b' : ℕ} (h : b ≤ b') : I.rIn b ≤ I.rIn b' := by
  unfold OrdIdx.rIn
  have : ((List.range b).map fun x => 1 + I.nb x).sum ≤ ((List.range b').map fun x => 1 + I.nb x).sum := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.range_add, List.map_append, List.sum_append]
    omega
  omega

include hF in
/-- **The numbers and list lengths of the ordinary layout** at a skeleton within `B` are at most `layMax`. -/
theorem ordLay_tyMaxAt {B dG NL : ℕ} (hB : tyMax Prog.shapeT (Shape.strip s₀) ≤ B) (hnl : T.nl ≤ NL)
    (hlen : ∀ b < T.nl, T.len b ≤ dG) (h2 : 2 ≤ dG) : tyMax rowsLayT (ordLayAt pf RT s₀) ≤ layMaxAt pf c B dG NL := by
  obtain ⟨hN, hk, hdl, -, hcat, hE⟩ := strip_bounds hB
  have ha : RT.codeA ≤ B := (show RT.codeA ≤ s₀.dims.length by rw [hF.dims]; exact RT.codeA_le).trans hdl
  have hcs : ∀ j, catSlot s₀ j ≤ B := fun j => by
    unfold catSlot
    by_cases hj : j < s₀.catGens.length
    · rw [List.getD_eq_getElem _ _ hj]; exact hcat _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hEB : ∀ cs : List ℕ, cs.length ≤ dG → (encBlocks s₀ (bas₀ s₀) cs).length ≤ (B * B * B + 1) ^ dG :=
    fun cs hcs => (RowsRd.encBlocks_length_le s₀ (bas₀ s₀) cs).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hcs))
  set I := ordIdxOfAt pf s₀ T RT.codeA with hI
  have hIN : I.N = s₀.mats.length := rfl
  have hIk : I.k = s₀.kdim := rfl
  have hInl : I.nl = T.nl := rfl
  have hInr : I.nr = (oRowsAt pf c T.nl).length := rfl
  have hnr : I.nr ≤ 1 + NL * NL + NL + npAt pf c + 1 := by
    rw [show I.nr = (oRowsAt pf c T.nl).length from rfl, length_oRowsAt]
    have := Nat.mul_le_mul hnl hnl
    omega
  have hnbD : I.nbD ≤ (B * B * B + 1) ^ dG := hEB _ (by simpa using h2)
  have hnb : ∀ b < T.nl, I.nb b ≤ (B * B * B + 1) ^ dG := fun b hb => hEB _ (by simpa using hlen b hb)
  have hsum : ((List.range T.nl).map fun b => 1 + I.nb b).sum ≤ NL * (1 + (B * B * B + 1) ^ dG) := by
    have := sum_map_le (fun b => 1 + I.nb b) (1 + (B * B * B + 1) ^ dG) (List.range T.nl)
      fun b hb => by have := hnb b (List.mem_range.1 hb); omega
    rw [List.length_range] at this
    exact this.trans (Nat.mul_le_mul_right _ hnl)
  have hR : I.rIn T.nl ≤ B + B + 2 + NL + (1 + NL * NL + NL + npAt pf c + 1) + (1 + (B * B * B + 1) ^ dG) +
      NL * (1 + (B * B * B + 1) ^ dG) := by
    show I.N + I.k + 2 + I.nl + I.nr + (1 + I.nbD) + _ ≤ _
    have : I.N ≤ B := hN
    have : I.k ≤ B := hk
    have : I.nl ≤ NL := hnl
    omega
  have hRM : I.rIn T.nl ≤ layMaxAt pf c B dG NL := by unfold layMaxAt; omega
  have hdec : I.dec ≤ I.rIn T.nl := by
    have := rIn_mono I (Nat.zero_le T.nl)
    unfold OrdIdx.rIn at this ⊢
    simp only [List.range_zero, List.map_nil, List.sum_nil] at this
    omega
  have hcoef : ∀ i < I.nr, I.coef i ≤ I.rIn T.nl := fun i hi => by
    have : I.coef i ≤ I.dec := by unfold OrdIdx.coef OrdIdx.dec; omega
    omega
  have hleaf : ∀ b < T.nl, I.leaf b ≤ I.rIn T.nl := fun b hb => by
    have : I.leaf b ≤ I.dec := by unfold OrdIdx.leaf OrdIdx.dec; show _ ≤ _ + _ + 2 + T.nl + _; omega
    omega
  have hrin : ∀ b < T.nl, I.rIn b ≤ I.rIn T.nl := fun b hb => rIn_mono I hb.le
  have hjA : I.jA ≤ I.rIn T.nl := by
    have : I.jA ≤ I.dec := by unfold OrdIdx.jA OrdIdx.dec; omega
    omega
  have heta : I.eta ≤ I.rIn T.nl := by
    have : I.eta ≤ I.dec := by unfold OrdIdx.eta OrdIdx.dec; omega
    omega
  have hM : B + qOfAt pf c + 2 * npAt pf c + 2 * dG + 20 + qOfAt pf c ^ 4 ≤ layMaxAt pf c B dG NL := by unfold layMaxAt; omega
  have hqM : qOfAt pf c ≤ layMaxAt pf c B dG NL := by omega
  have haM : RT.codeA ≤ layMaxAt pf c B dG NL := by omega
  have hnrM : I.nr + 3 ≤ layMaxAt pf c B dG NL := by unfold layMaxAt; omega
  have hnlM : T.nl ≤ layMaxAt pf c B dG NL := by unfold layMaxAt; omega
  have hdGM : 2 * dG + 8 ≤ layMaxAt pf c B dG NL := by omega
  have hrep : ∀ n ≤ 2 * dG + 8, tyMax (.list .nat) (List.replicate n RT.codeA) ≤ layMaxAt pf c B dG NL := fun n hn =>
    tyMax_nats_le (by simp; omega) fun x hx => by rw [List.eq_of_mem_replicate hx]; exact haM
  have e : ordLayAt pf RT s₀ = ((I.eta, I.dec, [(12, qOfAt pf c, qOfAt pf c)], ((List.range I.k).map (I.N + ·), [(RT.codeA, I.jA)])),
      (List.range T.nl).map (fun b => (I.leaf b, I.rIn b, List.replicate (T.len b) RT.codeA)),
      [RT.codeA, RT.codeA],
      (List.range (oRowsAt pf c T.nl).length).map I.coef,
      ((oRowsAt pf c T.nl).zipIdx.map fun p => (catSlot s₀ (RT.img p.1), I.coef p.2,
        List.replicate (T.len (T.leaf p.1)) RT.codeA, rowCodes RT.codeA T.len p.1)) ++
        [(catSlot s₀ RT.cupG, 12, [], [RT.codeA, RT.codeA]), (catSlot s₀ RT.pG, pSlotAt pf c, [RT.codeA, RT.codeA],
          [RT.codeA, RT.codeA])],
      (oRowsAt pf c T.nl).zipIdx.map fun p => (rowLhsAt pf c I.leaf p.1, [(I.coef p.2, I.leaf (T.leaf p.1))])) := rfl
  rw [e]
  refine tyMax_prod_le (tyMax_prod_le ?_ (tyMax_prod_le ?_ (tyMax_prod_le ?_ (tyMax_prod_le ?_ ?_))))
    (tyMax_prod_le ?_ (tyMax_prod_le ?_ (tyMax_prod_le ?_ (tyMax_prod_le ?_ ?_))))
  · exact heta.trans hRM
  · exact hdec.trans hRM
  · exact tyMax_toks_le (by simp; omega) fun t ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨by simp only; omega, hqM, hqM⟩
  · refine tyMax_nats_le (by simp; omega) fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi' := List.mem_range.1 hi
    have : I.N + i ≤ I.eta := by unfold OrdIdx.eta; omega
    omega
  · refine tyMax_list_le (by simp; omega) fun y hy => ?_
    simp only [List.mem_singleton] at hy
    subst hy
    exact tyMax_prod_le haM (hjA.trans hRM)
  · refine tyMax_list_le (by simp; omega) fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have hb' := List.mem_range.1 hb
    exact tyMax_prod_le ((hleaf b hb').trans hRM) (tyMax_prod_le ((hrin b hb').trans hRM)
      (hrep _ (by have := hlen b hb'; omega)))
  · exact tyMax_nats_le (by simp; omega) fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> exact haM
  · refine tyMax_nats_le (by simp; omega) fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (hcoef i (List.mem_range.1 hi)).trans hRM
  · refine tyMax_list_le (by simp; omega) fun y hy => ?_
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 hy
      dsimp only
      have hr := mem_oRows_of_zipIdxAt pf T hri
      have hi : i < (oRowsAt pf c T.nl).length :=
        (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hri)).1
      refine tyMax_prod_le (by exact (hcs _).trans (by omega)) (tyMax_prod_le ((hcoef i hi).trans hRM)
        (tyMax_prod_le (hrep _ (by have := hlen _ (T.leaf_lt r hr); omega)) (hrep _ (rowLen_leAt pf hlen hr))))
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      have hpS : pSlotAt pf c ≤ layMaxAt pf c B dG NL := by unfold pSlotAt layMaxAt npAt; omega
      rcases hy with rfl | rfl
      · exact tyMax_prod_le ((hcs _).trans (by omega)) (tyMax_prod_le (by show 12 ≤ _; omega)
          (tyMax_prod_le (hrep 0 (by omega)) (hrep 2 (by omega))))
      · exact tyMax_prod_le ((hcs _).trans (by omega)) (tyMax_prod_le hpS
          (tyMax_prod_le (hrep 2 (by omega)) (hrep 2 (by omega))))
  · refine tyMax_list_le (by simp; omega) fun y hy => ?_
    obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 hy
    dsimp only
    have hr := mem_oRows_of_zipIdxAt pf T hri
    have hi : i < (oRowsAt pf c T.nl).length :=
      (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hri)).1
    refine tyMax_prod_le ?_ (tyMax_list_le (by simp; omega) fun t ht => ?_)
    · cases r with
      | empty =>
        refine tyMax_toks_le (by simp [rowLhsAt]; omega) fun t ht => ?_
        simp only [rowLhsAt, List.mem_singleton] at ht
        subst ht
        exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
      | join a b =>
        obtain ⟨ha', hb'⟩ := mem_oRows_joinAt pf hr
        have h1 := (hleaf a ha').trans hRM
        have h2 := (hleaf b hb').trans hRM
        refine tyMax_toks_le (by simp [rowLhsAt, joinLhs]; omega) fun t ht => ?_
        simp only [rowLhsAt, joinLhs, List.mem_cons, List.mem_nil_iff, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
      | bend a =>
        have h1 := (hleaf a (mem_oRows_bendAt pf hr)).trans hRM
        refine tyMax_toks_le (by simp [rowLhsAt, bendLhs]; omega) fun t ht => ?_
        simp only [rowLhsAt, bendLhs, List.mem_cons, List.mem_nil_iff, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
      | pal k =>
        have hk' := mem_oRows_palAt pf hr
        have h1 : encSlotAt pf c k ≤ layMaxAt pf c B dG NL := by unfold encSlotAt layMaxAt npAt at *; omega
        refine tyMax_toks_le (by simp [rowLhsAt]; omega) fun t ht => ?_
        simp only [rowLhsAt, List.mem_singleton] at ht
        subst ht
        exact ⟨by simp only; omega, h1, by simp only; omega⟩
      | capX =>
        have heS : encSlotAt pf c 14 ≤ layMaxAt pf c B dG NL := by unfold encSlotAt layMaxAt npAt; omega
        have h12 : 12 ≤ layMaxAt pf c B dG NL := by unfold layMaxAt; omega
        have hq4 : qOfAt pf c ^ 4 ≤ layMaxAt pf c B dG NL := by unfold layMaxAt; omega
        have hlx : (rowLhsAt pf c (ordIdxOfAt pf s₀ T RT.codeA).leaf ORow.capX).length ≤ layMaxAt pf c B dG NL := by
          rw [show rowLhsAt pf c (ordIdxOfAt pf s₀ T RT.codeA).leaf ORow.capX = capXLhsAt pf c 12 from rfl, length_capXLhsAt]
          unfold layMaxAt npAt; omega
        refine tyMax_toks_le hlx fun t ht => ?_
        rcases (mem_capXLhsAt pf) ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
    · simp only [List.mem_singleton] at ht
      subst ht
      exact tyMax_prod_le ((hcoef i hi).trans hRM) ((hleaf _ (T.leaf_lt r hr)).trans hRM)

include hF in
/-- **The size of the data of the ordinary extension** at a skeleton within `B` is at most `ordDataB`. -/
theorem ordData_size_leAt {B dG NL LT : ℕ} (hB : tyMax Prog.shapeT (Shape.strip s₀) ≤ B) (hnl : T.nl ≤ NL)
    (hlen : ∀ b < T.nl, T.len b ≤ dG) (h2 : 2 ≤ dG)
    (hlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT) :
    tyNorm ordDataT (ordLayAt pf RT s₀, (List.range T.nl).map T.lit) ≤ ordDataBAt pf c B dG NL LT := by
  have h1 := tyNorm_le_tyBound rowsLayT (ordLayAt pf RT s₀) (ordLay_tyMaxAt pf RT hF hB hnl hlen h2)
  have h3 : tyNorm (.list (.list (.list Prog.numT))) ((List.range T.nl).map T.lit) ≤ NL * (LT + 1) := by
    show (((List.range T.nl).map T.lit).map fun y => tyNorm (.list (.list Prog.numT)) y + 1).sum ≤ _
    rw [List.map_map]
    have := sum_map_le _ (LT + 1) (List.range T.nl) fun b hb => by
      have := hlit b (List.mem_range.1 hb)
      show tyNorm (.list (.list Prog.numT)) (T.lit b) + 1 ≤ LT + 1
      omega
    rw [List.length_range] at this
    exact this.trans (Nat.mul_le_mul_right _ hnl)
  show tyNorm rowsLayT (ordLayAt pf RT s₀) + tyNorm (.list (.list (.list Prog.numT))) ((List.range T.nl).map T.lit) ≤ _
  unfold ordDataBAt
  omega

end Instance

/-! ### The size bound of the ordinary extension -/

/-- **The bound of the layout is computable** in the code and the bounds. -/
theorem layMax_computableAt : Computable fun x : SheetCode × ℕ × ℕ × ℕ => layMaxAt pf x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hc : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hB : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hN : Computable fun x : SheetCode × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hnp := mul.comp (Computable.const 2) (add.comp ((Prog.ordL_computableAt pf).comp hc) (Computable.const 8))
  have hE := natPow_primrec.to_comp.comp (add.comp (mul.comp (mul.comp hB hB) hB) (Computable.const 1)) hd
  have hRB := add.comp (add.comp (add.comp (add.comp (add.comp (add.comp hB hB) (Computable.const 2)) hN)
    (add.comp (add.comp (add.comp (add.comp (Computable.const 1) (mul.comp hN hN)) hN) hnp) (Computable.const 1)))
    (add.comp (Computable.const 1) hE)) (mul.comp hN (add.comp (Computable.const 1) hE))
  exact (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp hRB hB) ((qOf_computableAt pf).comp hc)) (mul.comp
    (Computable.const 2) hnp)) (mul.comp (Computable.const 2) hd)) (Computable.const 20))
    (natPow_primrec.to_comp.comp ((qOf_computableAt pf).comp hc) (Computable.const 4))).of_eq fun _ => rfl

/-- **The size bound of the data of the ordinary extension is computable** in the code and the bounds. -/
theorem ordDataB_computableAt :
    Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ => ordDataBAt pf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hc : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hB : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hNL : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hLT : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hl := (layMax_computableAt pf).comp (Computable.pair hc (Computable.pair hB (Computable.pair hd hNL)))
  exact (Primrec.nat_add.to_comp.comp ((tyBound_primrec rowsLayT).to_comp.comp hl)
    (Primrec.nat_mul.to_comp.comp hNL (Primrec.nat_add.to_comp.comp hLT (Computable.const 1)))).of_eq fun _ => rfl

/-- **The size bound of the ordinary extension is computable** in the code, the index bound `B`, the literal bound
`LL`, the word bound `dG` and the bounds `NL` and `LT` of the table. -/
theorem ordExtBound_computableAt : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ =>
    extBound ordDataT (ordExtEAt pf x.1) x.2.1 x.2.2.1 (ordDataBAt pf x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have hp1 : Computable fun p : (SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ) × Shape × ordDataT.denote => p.1.1 :=
    Computable.fst.comp Computable.fst
  have hp2 : Computable fun p : (SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ) × Shape × ordDataT.denote => p.2 :=
    Computable.snd
  have hΦ : Computable fun p : (SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ) × Shape × ordDataT.denote =>
      ordExtEAt pf p.1.1 p.2.1 p.2.2 := ((ordExtE_computableAt pf).comp (Computable.pair hp1 hp2)).of_eq fun _ => rfl
  have hc : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hB : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hL : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hNL : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hLT : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hn : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ =>
      ordDataBAt pf x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
    ((ordDataB_computableAt pf).comp (Computable.pair hc (Computable.pair hB (Computable.pair hd
      (Computable.pair hNL hLT))))).of_eq fun _ => rfl
  exact extBound_computable ordDataT (Φ := fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ => ordExtEAt pf x.1) hΦ hB hL hn

/-- `ordExtBound_computableAt` at the period of the procedure. -/
theorem ordExtBound_computable : Computable fun x : SheetCode × ℕ × ℕ × ℕ × ℕ × ℕ =>
    extBound ordDataT (ordExtE x.1) x.2.1 x.2.2.1 (ordDataB x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
  ordExtBound_computableAt codePeriod

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ} {T : OrdLitTableAt pf c L}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The size of the ordinary extension at a skeleton** is at most the size bound of the ordinary extension. -/
theorem ordExt_size_leAt (RT : OrdRealTableAt pf G R D hz T Gs) (hk : 0 < F.k) {s₀ : Shape} {A₀ : ℕ → FM}
    (hF : SkelFacts G R D hz prm bnd (ordDeclAt pf c L T.J) Gs s₀ A₀) {dd LL : ℕ}
    (hW : ∀ h ∈ ordDeclAt pf c L T.J, h.Within dd LL) {dG NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hlen : ∀ b < T.nl, T.len b ≤ dG) (h2 : 2 ≤ dG)
    (hlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT) :
    tyNorm (.list Prog.slotT) ((ordTlAt pf RT hF hk (ordRinAt pf RT)).map DSlot.entry) +
      tyNorm (.list Prog.extraT) (ordExtraAt pf RT hF hk (ordRinAt pf RT)) ≤
        extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) LL (ordDataBAt pf c (bnd prm.skel) dG NL LT) :=
  hF.extSize_le hW (ordExtEAt pf c) (ordData_size_leAt pf RT hF hF.bound hnl hlen h2 hlit)
    (ordExtE_eqAt pf RT hF hk (ordRinAt pf RT))

open SymPlGH.Assembly SymPlGH.Decision.Replica SymPlGH.GHStatement in
/-- **The listed data of the ordinary branch at every skeleton** (for Theorem 43.9) when the
size bound of the ordinary extension fits the integers. -/
theorem skelSupply_ordRows_extAt [NeZero (nCls c)] (RT : OrdRealTableAt pf G R D hz T Gs) (hk : 0 < F.k)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c L T.J).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c L T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1) {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j))
    {q : ℕ} (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) (hFRT : (EdgeProblem.ordinary P).FRT)
    (hd : Denotes c (.ordinary P))
    (hnat : ∀ b < T.nl, ∀ M, CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M →
      fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz G R D hz [RT.codeA, RT.codeA]) (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRinAt pf RT b)) ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c))
            (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)))
    {more : SheetCode → Shape → RowsLayout → Ids}
    {hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2} (hm : more = ordMoreAt pf) :
    SkelSupply G R D hz prm bnd (rowsValid (ordDataAt pf more hmore) c) (rowsTests (ordDataAt pf more hmore) c) (· = L) :=
  skelSupply_ordRowsAt pf RT hk hGs hcnt hW hlen h2 hpal P hS hFRT hd hnat
    (fun _ _ hF => (ordExt_size_leAt pf RT hk hF hW hnl hlen h2 hlit).trans hext) hm

end Supply

end SymPlGH.Decision.Compile.Bal.OrdPal
