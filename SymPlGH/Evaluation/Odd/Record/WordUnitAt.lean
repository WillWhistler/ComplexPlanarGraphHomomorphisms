module

public import SymPlGH.Evaluation.Odd.Record.ElemExpStateAt
public import SymPlGH.Evaluation.Odd.Record.Cut.CutExchange
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerJoinAt
public import SymPlGH.Evaluation.Odd.Record.LeafFamilies
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTestsAt

/-!
# The exchanges of letters and the unit of a letter at a member

Lemma 15.24 (an adjacent exchange conjugates the class subgroups and intertwines the full projections; the unit
used in the recursion).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.swapN`, `PhaseComp.swapsN`: the exchange of the letters at the positions `j, j + 1` of a word as an actual
  map (the symmetry of the two letters tensored with the identities of the other letters), and the composite of a
  list of exchanges.
* `PhaseComp.swapN_spec`: the exchange acts in the fibre by the graded exchange of the two positions.
* `PhaseComp.swapN_comp_wordMul`: **the exchange is multiplicative** on a word of read pieces.
* `PhaseComp.swapN_comp_corner`: **the exchange carries the corner of a class map to the corner of the exchanged
  class map**.
* `PhaseComp.wordProd_corner_unit`, `PhaseComp.corner_unit_law`: **the corner of a prefix extended by a letter absorbs
  the corner of the prefix tensored with the unit of the letter** (Section 15).
* `PhaseComp.swapL`, `PhaseComp.swap_sMul`, `PhaseComp.swapL_cornerL`: the exchange on the elements is multiplicative
  and carries a corner projection to the corner projection by the exchanged corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)
open RecordDatum
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (swapRoute swapFin)
open VerShared (RouteValid routeValid_id routeValid_swap gradedRoute opCoords classAverageOp clsL clsR)

variable {V : VerShared R laws} {A : PhaseAction V}

/-! ## The exchange of two letters -/

variable (C : PhaseComp A)

/-- The exchange at the first two positions of a word, as an actual map. -/
def swapN0 : ∀ w : List (Fin V.pieces), C.NMor w (CombExt.swapAt w 0)
  | [] => NMor.id C []
  | [x] => NMor.id C [x]
  | x :: y :: Q => (NMor.symm C x y).tensor (NMor.id C Q)

/-- **The exchange of the letters at the positions `j, j + 1`** of a word at the member, as an actual map: the
symmetry of the two letters tensored with the identities of the other letters (the identity if `j + 1` is not a
position). -/
def swapN : ∀ (w : List (Fin V.pieces)) (j : ℕ), C.NMor w (CombExt.swapAt w j)
  | w, 0 => C.swapN0 w
  | [], _ + 1 => NMor.id C []
  | b :: w, j + 1 => (NMor.id C [b]).tensor (swapN w j)

/-- **The composite of the exchanges** at a list of positions, in order. -/
def swapsN : ∀ (w : List (Fin V.pieces)) (js : List ℕ), C.NMor w (CombExt.swapsWord w js)
  | w, [] => NMor.id C w
  | w, j :: js => (swapsN (CombExt.swapAt w j) js).comp (C.swapN w j)

/-- **The exchange acts in the fibre by the graded exchange of the two positions**: `swapN w j` conjugates operator
coordinates by `gradedRoute w (swapAt w j) (swapRoute w j)`. -/
theorem swapN_spec : ∀ (w : List (Fin V.pieces)) (j : ℕ),
    RouteValid (V := V) w (CombExt.swapAt w j) (swapRoute w j) ∧ ConjBy (C.swapN w j) (swapRoute w j)
  | x :: y :: Q, 0 => ⟨routeValid_swap x y Q, conjBy_swap x y Q⟩
  | [], 0 => ⟨routeValid_id [] fun _ _ => rfl, conjBy_id [] fun _ _ => rfl⟩
  | [x], 0 => ⟨routeValid_id [x] fun _ _ => rfl, conjBy_id [x] fun _ _ => rfl⟩
  | [], _ + 1 => ⟨routeValid_id [] fun _ _ => rfl, conjBy_id [] fun _ _ => rfl⟩
  | b :: w, j + 1 => ⟨(swapN_spec w j).1.shift b, (swapN_spec w j).2.idTensor b⟩

/-- **The exchange is multiplicative** (Lemma 15.24; the exchange intertwines the products): on a word of
read pieces, the exchange of the letters at the positions `i, i + 1` composed with the word product is the word
product of the exchanged word composed with the tensor square of the exchange. -/
theorem swapN_comp_wordMul (w : List (Fin V.pieces)) (i : ℕ) (hw : C.LiveWord w) :
    (C.swapN w i).comp (NMor.wordMul C w) =
      (NMor.wordMul C (CombExt.swapAt w i)).comp ((C.swapN w i).tensor (C.swapN w i)) := by
  obtain ⟨hv, hc⟩ := C.swapN_spec w i
  have hw' : C.LiveWord (CombExt.swapAt w i) := routeValid_liveWord hv hw
  have hu := VerShared.gradedRoute_swapRoute_unitary (V := V) w i
  apply NMor.ω_injective
  rw [NMor.ω_comp, NMor.ω_comp, NMor.ω_tensor]
  refine VerShared.siteMatrix_ext_opCoords fun X Y => ?_
  have hk : siteKron (C.swapN w i).ω (C.swapN w i).ω * siteKron (opCoords w X) (opCoords w Y) =
      siteKron ((C.swapN w i).ω * opCoords w X) ((C.swapN w i).ω * opCoords w Y) := by
    unfold siteKron
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]
  have hL : (C.swapN w i).ω * (NMor.wordMul C w).ω * siteKron (opCoords w X) (opCoords w Y) =
      opCoords (CombExt.swapAt w i) (gradedRoute w (CombExt.swapAt w i) (swapRoute w i) * (X * Y) *
        (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ) := by
    rw [Matrix.mul_assoc, opCoords_mul w hw, hc hw]
  have hR : (NMor.wordMul C (CombExt.swapAt w i)).ω * siteKron (C.swapN w i).ω (C.swapN w i).ω *
      siteKron (opCoords w X) (opCoords w Y) =
      opCoords (CombExt.swapAt w i) (gradedRoute w (CombExt.swapAt w i) (swapRoute w i) * X *
        (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ *
        (gradedRoute w (CombExt.swapAt w i) (swapRoute w i) * Y *
          (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ)) := by
    rw [Matrix.mul_assoc, hk, hc hw X, hc hw Y, opCoords_mul _ hw']
  rw [hL, hR]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ, hu, Matrix.one_mul]

/-- **The exchange carries the corner of a class map to the corner of the exchanged class map** (Lemma 15.24: the
exchange conjugates the class subgroups and intertwines the full projections): on a word of read pieces, for corners
`D`, `D'` of `w` and of the exchanged word whose fibre images are the class averages of `cls` and of
`cls' = cls ∘ swap`, `sw ∘ D = D'`. -/
theorem swapN_comp_corner (w : List (Fin V.pieces)) (J : ℕ) (hJ : J + 1 < w.length) (hw : C.LiveWord w)
    {Cl : Type} [DecidableEq Cl] (cls : Fin w.length → Cl) (hcls : ∀ i j, cls i = cls j → w.get i = w.get j)
    (cls' : Fin (CombExt.swapAt w J).length → Cl) (hcls' : ∀ i, cls' i = cls (swapFin w J hJ i))
    (D : C.NMor [] w) (hD : D.ω = opCoords w (V.classAverageOp w cls))
    (D' : C.NMor [] (CombExt.swapAt w J))
    (hD' : D'.ω = opCoords (CombExt.swapAt w J) (V.classAverageOp (CombExt.swapAt w J) cls')) :
    (C.swapN w J).comp D = D' := by
  apply NMor.ω_injective
  rw [NMor.ω_comp, hD, hD', (C.swapN_spec w J).2 hw (V.classAverageOp w cls),
    VerShared.swap_conj_classAverageOp w J hJ cls hcls cls' hcls']

/-! ## The unit of a letter beside a corner -/

variable {C}

/-- **The corner of a prefix extended by a letter absorbs the corner of the prefix tensored with the unit of the
letter, on both sides** (Lemma 15.24, subgroup inclusion), on a word of read pieces. -/
theorem wordProd_corner_unit (A₁ : List (Fin V.pieces)) (b : Fin V.pieces) {Cl : Type} [DecidableEq Cl]
    (cls : Fin (A₁ ++ [b]).length → Cl) (hcls : ∀ i j, cls i = cls j → (A₁ ++ [b]).get i = (A₁ ++ [b]).get j)
    (hU : C.LiveWord (A₁ ++ [b])) (D : C.NMor [] (A₁ ++ [b]))
    (hD : D.ω = opCoords (A₁ ++ [b]) (V.classAverageOp (A₁ ++ [b]) cls)) (D₁ : C.NMor [] A₁)
    (hD₁ : D₁.ω = opCoords A₁ (V.classAverageOp A₁ (clsL A₁ [b] cls))) :
    wordProd D (D₁.tensor (NMor.unitWord C [b])) = D ∧ wordProd (D₁.tensor (NMor.unitWord C [b])) D = D :=
  wordProd_corner_tensor A₁ [b] cls hcls hU D hD D₁ (NMor.unitWord C [b]) hD₁ (by
    rw [VerShared.classAverageOp_of_length_le_one (V := V) (by simp)]
    exact NMor.ω_unitWord_eq [b] fun p hp => hU p (List.mem_append_right _ hp))

/-- **The identity of a level is the projected tensor of the identity of the level below with the unit of the
letter** (Lemma 15.24, the unit used in the recursion): `D_{k+1} (D_k ⊗ u) D_{k+1} = D_{k+1}`, on a
word of read pieces. -/
theorem corner_unit_law {a : ℕ → Fin V.pieces} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {cl : ℕ → Cl}
    (hcl : ∀ i j, cl i = cl j → a i = a j) (Dn : ∀ k, C.NMor [] (pfx a k))
    (hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) (k : ℕ)
    (hU : C.LiveWord (pfx a (k + 1))) :
    C.cornerL (Dn (k + 1)).1 (A.sTen (Dn k).1 (NMor.unitWord C [a k]).1) = (Dn (k + 1)).1 := by
  have h1 := (wordProd_corner_unit (pfx a k) (a k) (clsPfx cl a (k + 1)) (clsPfx_refines cl a hcl (k + 1)) hU
    (Dn (k + 1)) (hD (k + 1)) (Dn k) (hD k)).1
  have e1 : C.sMul (pfx a (k + 1)) (Dn (k + 1)).1 (A.sTen (Dn k).1 (NMor.unitWord C [a k]).1) = (Dn (k + 1)).1 :=
    congrArg Subtype.val h1
  exact (congrArg (fun t => C.sMul (pfx a (k + 1)) t (Dn (k + 1)).1) e1).trans
    (congrArg Subtype.val (PhaseComp.wordProd_corner_self hU (clsPfx cl a (k + 1))
      (clsPfx_refines cl a hcl (k + 1)) (Dn (k + 1)) (hD (k + 1))))

/-! ## The exchange on elements -/

variable (C)

/-- **The exchange at the positions `i, i + 1` on the elements of a word**, transported to a word equal to the
exchanged word. -/
def swapL (w : List (Fin V.pieces)) (i : ℕ) {w' : List (Fin V.pieces)} (h : CombExt.swapAt w i = w') :
    A.St w →ₗ[L.K] A.St w' :=
  (A.castW h).comp (ocompL laws (C.swapN w i).1)

/-- The left swap applies the swap map and casts. -/
theorem swapL_apply (w : List (Fin V.pieces)) (i : ℕ) {w' : List (Fin V.pieces)} (h : CombExt.swapAt w i = w')
    (y : A.St w) : C.swapL w i h y = A.castW h (ocomp laws (C.swapN w i).1 y) := rfl

variable {C}

/-- **An actual map sends open-end elements to open-end elements.** -/
theorem isOE_nmor_ocomp (hA : A.Laws) {K K' : List (Fin V.pieces)} (f : C.NMor K K') {x : A.St K}
    (hx : A.IsOE K x) : A.IsOE K' (ocomp laws f.1 x) := by
  have hb := C.actual_bimodule _ f.2
  refine ⟨R.leftLinear_compNode laws hb.1 _, olin_ocomp hb.2.2 hx.2.1, ?_⟩
  rw [ocomp_assoc, (PhaseWire.projWord_comp_actual hA f.2).1]

/-- Left swaps keep opened elements opened. -/
theorem isOE_swapL (hA : A.Laws) (w : List (Fin V.pieces)) (i : ℕ) {w' : List (Fin V.pieces)}
    (h : CombExt.swapAt w i = w') {y : A.St w} (hy : A.IsOE w y) : A.IsOE w' (C.swapL w i h y) :=
  A.isOE_castW h (isOE_nmor_ocomp hA _ hy)

/-- **The exchange of a product of open-end elements is the product of the exchanged elements**, on a word of read
pieces. -/
theorem swap_sMul (w : List (Fin V.pieces)) (i : ℕ) (hw : C.LiveWord w) {x y : A.St w} (hx : A.IsOE w x) :
    ocomp laws (C.swapN w i).1 (C.sMul w x y) =
      C.sMul (CombExt.swapAt w i) (ocomp laws (C.swapN w i).1 x) (ocomp laws (C.swapN w i).1 y) := by
  have hfb := C.actual_bimodule _ (C.swapN w i).2
  have hin : ocomp laws ((C.swapN w i).tensor (C.swapN w i)).1 (A.sTen x y) =
      A.sTen (ocomp laws (C.swapN w i).1 x) (ocomp laws (C.swapN w i).1 y) := by
    show ocomp laws (ocast R (A.nw_append w w).symm (A.nw_append _ _).symm
        (otensor laws (C.swapN w i).1 (C.swapN w i).1))
        (ocast R (by rw [A.nw_nil]; rfl) (A.nw_append w w).symm (otensor laws x y)) =
      ocast R (by rw [A.nw_nil]; rfl) (A.nw_append _ _).symm
        (otensor laws (ocomp laws (C.swapN w i).1 x) (ocomp laws (C.swapN w i).1 y))
    rw [← ocast_ocomp, otensor_ocomp laws _ _ _ _ hx.2.1 hfb.2.1]
  have h : ocomp laws (ocomp laws (C.swapN w i).1 (NMor.wordMul C w).1) (A.sTen x y) =
      ocomp laws (ocomp laws (NMor.wordMul C (CombExt.swapAt w i)).1 ((C.swapN w i).tensor (C.swapN w i)).1)
        (A.sTen x y) :=
    congrArg (fun f => ocomp laws f (A.sTen x y)) (congrArg Subtype.val (C.swapN_comp_wordMul w i hw))
  rw [sMul, ocomp_assoc, h, ← ocomp_assoc, hin]
  rfl

/-- **The exchange of a corner projection is the corner projection by the exchanged corner**, on a word of read
pieces. -/
theorem swapL_cornerL (hA : A.Laws) (w : List (Fin V.pieces)) (i : ℕ) (hw : C.LiveWord w)
    {w' : List (Fin V.pieces)} (h : CombExt.swapAt w i = w') {D : A.St w} (hD : A.IsOE w D) {y : A.St w}
    (hy : A.IsOE w y) : C.swapL w i h (C.cornerL D y) = C.cornerL (C.swapL w i h D) (C.swapL w i h y) := by
  subst h
  show ocomp laws (C.swapN w i).1 (C.sMul w (C.sMul w D y) D) =
    C.sMul _ (C.sMul _ (ocomp laws (C.swapN w i).1 D) (ocomp laws (C.swapN w i).1 y)) (ocomp laws (C.swapN w i).1 D)
  rw [swap_sMul w i hw (isOE_sMul hA w hD hy), swap_sMul w i hw hD]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
