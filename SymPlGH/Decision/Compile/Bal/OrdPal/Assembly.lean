module

public import SymPlGH.Decision.Compile.Bal.OrdPal.PalDraw
public import SymPlGH.Decision.Compile.Bal.OrdPal.PalAdj
public import SymPlGH.Decision.Compile.Bal.OrdPal.Sound
public import SymPlGH.Decision.Compile.Bal.OrdPal.Encode
public import SymPlGH.Decision.Compile.Bal.OddPal.Hadj

@[expose] public section

attribute [local simp] Function.swap

/-!
# Drawn tables in the span of the row table of the carrier

Theorem 43.4 for the ordinary palette, on the replica with the sole self-dual carrier
`A`, encoding `A` identically and `X` isometrically in `A A`; with the step on representatives this proves
soundness for any passing data. The rows live in the word category of all matrices on the carrier, with
physical literals containing the encoded cup of `A` and `J J⁺`, the encoded primitive states of the palette, the
self-pairing of `X` bent through the carrier (Section 43: the self-pairing and the cup of `X` are
extra maps), and a row table passing the leaf, join and bend rows of Section 43:

* `genL_capX`: the encoded self-pairing of `X` is the bent self-pairing closed by the nested coordinate cap of the
  four letters `A` of `X X` (`genL_adj_bendF`), a generated map of the sweep of the carrier; the encoded cup of `X`
  is the encoded primitive state of the identity of `X`.
* `drawn_mem_rowSpan`: the conjugate drawn table of every two-mark graph whose marks have degree divisible by
  `l` is a map of the row span `Σ A u_a` of the carrier (the containment through prefixes). It is a
  literal state of the two sorts
  (`drawn_conj_litF`), hence a generated state of their sweep (`genL_of_litGen` with `palette_hadj`); the
  encodings of the cups and caps of the two sorts are generated maps of the sweep of the carrier, hence so are the
  encodings of all physical maps of the two sorts (`genL_carEnc`) and the encoding of the drawn table
  (`genS_carEnc`), unchanged on the word `A A`. So it lies in the span of the sweep (`genS_state_mem`) and in the
  row span (`rows_containment`).
* `ordRowContainment_of`: the row containment of passing certificates follows from their row data
  (`OrdCertRows`: the encoding `J` with its left inverse, physical literals of the carrier, the coordinate dual
  of the carrier and leaves passing the rows of Section 43, and the decoded readings of physical maps after leaves
  in the span of the decoded test values), and with it `ordOdd_branchSound_of_rows` gives `BranchSound` of the
  branch.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly
open PlanarHom SymPlGH

local notation "wsD" => SymPlGH.Decision.Diagram.wsize

/-- The sorts as letters of the word category. -/
abbrev sortL : Bool → Bool ⊕ Empty := Sum.inl

/-- **The literal primitive states of the palette** on their words. -/
def palPrims {Col : Type} [DecidableEq Col] [Fintype Col] [ColNum Col] [Nonempty Col] (P : PalData Col)
    (W : Word (Bool ⊕ Empty)) : Set FM :=
  {p | ∃ (g : Gen) (adj : Bool), W = wT sortL ((g.srcA adj).reverse ++ g.tgtA adj) ∧
    p = flat (C := Col) ((g.srcA adj).length + (g.tgtA adj).length) 0 (sigmaA P g adj)}

/-- The colours of the mixed replica of a code: one class per digit. -/
abbrev ordColAt (c : SheetCode) : Type := Fin (ordDegAt pf c) → Fin (nCls c)

/-- `ordColAt` at the period of the procedure. -/
abbrev ordCol := @ordColAt codePeriod

/-- The literal size of a letter of the replica. -/
abbrev qRAt (c : SheetCode) : ℕ := Fintype.card (ordColAt pf c)

/-- `qRAt` at the period of the procedure. -/
abbrev qR := @qRAt codePeriod

section Carrier

variable {Col : Type} [DecidableEq Col] [Fintype Col] [ColNum Col] [Nonempty Col]

local notation "q" => Fintype.card Col

/-- **The cups and caps of the two sorts**, a literal base closed under adjoints. -/
def cupBase (P : PalData Col) (X Y : Word (Bool ⊕ Empty)) (t : FM) : Prop :=
  ∃ s, (X = .empty ∧ Y = wT sortL [s, s] ∧ t = flat (C := Col) 2 0 (cupT P s)) ∨
    (X = wT sortL [s, s] ∧ Y = .empty ∧ t = fadj (q ^ 2) 1 (flat (C := Col) 2 0 (cupT P s)))

/-- **The encoded primitive states of the palette** on the words of the carrier. -/
def primEnc (P : PalData Col) (J Jp : FM) (W : Word (Unit ⊕ Empty)) : Set FM :=
  {p | ∃ W₂, carW W₂ = W ∧ ∃ σ ∈ palPrims P W₂, p = carEnc q J Jp .empty W₂ σ}

/-- The cup base maps are closed under adjoints. -/
theorem cupBase_sym (P : PalData Col) (X Y : Word (Bool ⊕ Empty)) (t : FM) (h : cupBase P X Y t) :
    cupBase P Y X (fadj (wsD (sz2 q) Y) (wsD (sz2 q) X) t) := by
  obtain ⟨s, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · refine ⟨s, Or.inr ⟨rfl, rfl, ?_⟩⟩
    rw [wsize_wT (fun _ => rfl)]; rfl
  · refine ⟨s, Or.inl ⟨rfl, rfl, ?_⟩⟩
    rw [wsize_wT (fun _ => rfl)]
    exact fadj_fadj ((boxed_flat 2 0 _).mono rfl (pow_zero _))

/-- Every cup base map is boxed to the sizes of its words. -/
theorem cupBase_boxed (P : PalData Col) (X Y : Word (Bool ⊕ Empty)) (t : FM) (h : cupBase P X Y t) :
    Boxed (wsD (sz2 q) Y) (wsD (sz2 q) X) t := by
  obtain ⟨s, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · rw [wsize_wT (fun _ => rfl)]
    exact (boxed_flat 2 0 _).mono rfl (pow_zero _)
  · rw [wsize_wT (fun _ => rfl)]
    exact (boxed_fadj _ _ _).mono rfl rfl

/-- **The encoding of the tested word `A A` is trivial.** -/
theorem carEnc_AA {J Jp t : FM} (ht : Boxed (q ^ 2) 1 t) :
    carEnc q J Jp .empty (wT sortL [false, false]) t = t := by
  have hl : legJ q J (wT sortL [false, false]) = fid (q * (q * 1)) := by
    show fkron q q (q * 1) (q * 1) (fid q) (fkron q q 1 1 (fid q) (fid 1)) = _
    rw [fkron_fid, fkron_fid]
  unfold carEnc
  rw [hl]
  show fmul (q * (q * 1)) (q * (q * 1)) 1 (fid (q * (q * 1))) (fmul (q * (q * 1)) 1 1 t (fid 1)) = t
  have ht' : Boxed (q * (q * 1)) 1 t := by rw [Nat.mul_one, ← pow_two]; exact ht
  rw [fmul_fid_right ht', fmul_fid_left ht']

/-- The four letters `A` of the encoded word `X X`, right nested. -/
def carXX : Word (Unit ⊕ Empty) := wT (fun _ : Unit => carL) [(), (), (), ()]

/-- **The self-pairing of `X` bent through the carrier** (for Theorem 43.4): the bent state of the adjoint of the
encoded cup `w` of `X`, on the four letters `A` of `X X`. -/
def capXVal (w : FM) : FM := OddPal.bendF Col 4 0 (fadj (q ^ 4) (q ^ 0) w)

/-- **The primitive states of the carrier**: the encoded primitive states of the palette and the bent self-pairing
of `X`. -/
def primX (P : PalData Col) (J Jp : FM) (W : Word (Unit ⊕ Empty)) : Set FM :=
  {p | p ∈ primEnc P J Jp W ∨ (W = carXX ∧
    p = capXVal (Col := Col) (carEnc q J Jp .empty (wT sortL [true, true]) (flat (C := Col) 2 0 (cupT P true))))}

/-- The carrier word `XX` has size `q^4`. -/
theorem wsize_carXX : wsD (sz1 q) carXX = q ^ 4 := wsize_wT (fun _ => rfl) _

/-- The cap value `capXVal` is boxed at `q^4 × 1`. -/
theorem boxed_capXVal (w : FM) : Boxed (q ^ 4) 1 (capXVal (Col := Col) w) := by
  unfold capXVal OddPal.bendF
  exact (boxed_flat (C := Col) (4 + 0) 0 _).mono (by rw [Nat.add_zero]) (pow_zero q)

/-- The carrier of the word `true true` has size `q^4`. -/
theorem wsize_carW_XX : wsD (sz1 q) (carW (wT sortL [true, true])) = q ^ 4 := by
  show q * q * (q * q * 1) = q ^ 4
  ring

/-- **The coordinate cup of the carrier** as a literal state of colour lists, from the encoded cup of `A`. -/
theorem cupA_litF (P : PalData Col) {J Jp : FM} {basePh : Word (Unit ⊕ Empty) → Word (Unit ⊕ Empty) → FM → Prop}
    (hcupA : LitGen (sz1 q) basePh .empty (carW (wT sortL [false, false]))
      (carEnc q J Jp .empty (wT sortL [false, false]) (flat (C := Col) 2 0 (cupT P false)))) (s : Unit) :
    LitF (sz1 q) basePh .empty (wT (fun _ : Unit => carL) [id s, s]) 0 2
      fun y _ => pairD (fun _ : Col => (1 : ℂ)) y := by
  refine ⟨(pow_zero q).symm, wsize_wT (fun _ => rfl) _, ?_⟩
  rw [carEnc_AA ((boxed_flat 2 0 _).mono rfl (pow_zero _))] at hcupA
  have e : flat (C := Col) 2 0 (cupT P false) = flat (C := Col) 2 0 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y :=
    flat_congr fun y x hy _ => by
      match y, hy with
      | [a, b], _ => simp [cupT, pairD, cw]
  rw [e] at hcupA
  exact hcupA

/-- A primitive state on a word of the carrier is a generated state of the sweep. -/
theorem genL_prim_mem {primL : Word (Unit ⊕ Empty) → Set FM}
    {basePh : Word (Unit ⊕ Empty) → Word (Unit ⊕ Empty) → FM → Prop} {W : Word (Unit ⊕ Empty)} {t : FM}
    (hb : Boxed (wsD (sz1 q) W) 1 t) (ht : t ∈ primL W) :
    GenL (sz1 q) (LPh (sz1 q) basePh) (primsOn (sz1 q) primL) .empty W t := by
  have hb' : Boxed (osize (real (letterOn (Unit ⊕ Empty) (sz1 q)) W))
      (osize (𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 q))))) t := by
    rw [osize_real, osize_unit]; exact hb
  have e : toFM (ofFMOn t : 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 q))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 q)) W) =
      t := toFM_ofFMOn_of_boxed hb'
  have hm : (ofFMOn t : 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 q))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 q)) W) ∈
      primsOn (sz1 q) primL W := by
    show toFM _ ∈ primL W
    rw [e]; exact ht
  exact ⟨_, GenS.prim hm, e⟩

/-- **The encoded self-pairing of `X` is generated** (for Theorem 43.4): the adjoint of the encoded cup of `X` is
the bent self-pairing, a primitive state of the carrier, closed by the nested coordinate cap of the four letters
`A` of `X X`. -/
theorem genL_capX (P : PalData Col) {J Jp : FM}
    {basePh : Word (Unit ⊕ Empty) → Word (Unit ⊕ Empty) → FM → Prop}
    (hbox : ∀ X Y t, basePh X Y t → Boxed (wsD (sz1 q) Y) (wsD (sz1 q) X) t)
    (hcupA : LitGen (sz1 q) basePh .empty (carW (wT sortL [false, false]))
      (carEnc q J Jp .empty (wT sortL [false, false]) (flat (C := Col) 2 0 (cupT P false)))) :
    GenL (sz1 q) (LPh (sz1 q) basePh) (primsOn (sz1 q) (primX P J Jp)) (carW (wT sortL [true, true])) .empty
      (fadj (wsD (sz1 q) (carW (wT sortL [true, true]))) (wsD (sz1 q) (carW .empty))
        (carEnc q J Jp .empty (wT sortL [true, true]) (flat (C := Col) 2 0 (cupT P true)))) := by
  set w := carEnc q J Jp .empty (wT sortL [true, true]) (flat (C := Col) 2 0 (cupT P true)) with hw
  have hwb : Boxed (q ^ 4) (q ^ 0) w := by
    have hw0 : Boxed (wsD (sz1 q) (carW (wT sortL [true, true]))) (wsD (sz1 q) (carW .empty)) w :=
      boxed_carEnc _ _ _
    rw [wsize_carW_XX] at hw0
    exact hw0.mono rfl (pow_zero q).symm
  have key : GenL (sz1 q) (LPh (sz1 q) basePh) (primsOn (sz1 q) (primX P J Jp)) carXX .empty
      (fadj (wsD (sz1 q) carXX) 1 (OddPal.bendF Col 0 4 w)) :=
    OddPal.genL_adj_bendF (Col := Col) (nL := sz1 q) (lt := fun _ : Unit => carL) (fun _ => rfl) id
      (fun _ => rfl) (cupA_litF P hcupA) (primX P J Jp) [] [(), (), (), ()] (F := w) (Or.inr ⟨rfl, rfl⟩)
  have hcoh := RowsCoh.coh_of_wlistL (nL := sz1 q) (base := basePh) (X := carW (wT sortL [true, true]))
    (Y := carXX) rfl
  have h1 := (genL_of_ph basePh (primX P J Jp) hbox hcoh.2).comp key
  have e : fmul (wsD (sz1 q) .empty) (wsD (sz1 q) carXX) (wsD (sz1 q) (carW (wT sortL [true, true])))
      (fadj (wsD (sz1 q) carXX) 1 (OddPal.bendF Col 0 4 w)) (fid (wsD (sz1 q) (carW (wT sortL [true, true])))) =
      fadj (wsD (sz1 q) (carW (wT sortL [true, true]))) (wsD (sz1 q) (carW .empty)) w := by
    rw [OddPal.bendF_zero (hwb.mono rfl (pow_zero q)), wsize_carXX, wsize_carW_XX]
    exact fmul_fid_right (boxed_fadj _ _ _)
  rw [e] at h1
  exact h1

end Carrier

/-- **The conjugate drawn table lies in the row span of the carrier** (Theorem 43.4 for the ordinary palette, with
`X` encoded in `A A`): from the encoded cup of `A` and `J J⁺` as physical literals and the rows of the encoded
primitive states of the palette and of the bent self-pairing of `X`. -/
theorem drawn_mem_rowSpanAt {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode}
    {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
    (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase) [NeZero (nCls c)]
    {J Jp : FM} {v : ℝ} (hv : v ≠ 0) (hJ : Boxed (qRAt pf c * qRAt pf c) (qRAt pf c) J) (hJpb : Boxed (qRAt pf c) (qRAt pf c * qRAt pf c) Jp)
    (hJp : Jp = (v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) J)
    (hpj : fmul (qRAt pf c) (qRAt pf c * qRAt pf c) (qRAt pf c) Jp J = fid (qRAt pf c))
    (basePh : Word (Unit ⊕ Empty) → Word (Unit ⊕ Empty) → FM → Prop)
    (hbox : ∀ X Y t, basePh X Y t → Boxed (wsD (sz1 (qRAt pf c)) Y) (wsD (sz1 (qRAt pf c)) X) t)
    (hcupA : LitGen (sz1 (qRAt pf c)) basePh .empty (carW (wT sortL [false, false]))
      (carEnc (qRAt pf c) J Jp .empty (wT sortL [false, false])
        (flat (C := ordColAt pf c) 2 0 (cupT (ordRepAt pf c (envOf L)) false))))
    (hP : LitGen (sz1 (qRAt pf c)) basePh (carW (.letter (.inl true))) (carW (.letter (.inl true)))
      (fmul (qRAt pf c * qRAt pf c) (qRAt pf c) (qRAt pf c * qRAt pf c) J Jp))
    {ι : Type} (T : ι → Word (Unit ⊕ Empty))
    (u : ∀ a, 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (T a))
    (Du : LetterDuals (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))))
    (hcap : ∀ y, LPh (sz1 (qRAt pf c)) basePh (U := .tensor (.letter (Du.dual y)) (.letter y)) (V := .empty) (Du.cap y))
    (hempty : 𝟙 (𝟙_ _) ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u .empty)
    (hleaf : ∀ X, ∀ σ ∈ primsOn (sz1 (qRAt pf c)) (primEnc (ordRepAt pf c (envOf L)) J Jp) X,
      σ ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u X)
    (hcapX : (ofFMOn (capXVal (Col := ordColAt pf c) (carEnc (qRAt pf c) J Jp .empty (wT sortL [true, true])
        (flat (C := ordColAt pf c) 2 0 (cupT (ordRepAt pf c (envOf L)) true)))) :
        𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) carXX) ∈
      RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u carXX)
    (hjoin : ∀ b c', (λ_ (𝟙_ _)).inv ≫ (u b ⊗ₘ u c') ∈
      RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (.tensor (T b) (T c')))
    (hbend : ∀ y a, Du.cup y ≫ (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) y ◁
      ((λ_ ((letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (Du.dual y))).inv ≫
        u a ▷ (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (Du.dual y)) ∈
      RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (.tensor (.letter y) (.tensor (T a) (.letter (Du.dual y)))))
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0] (G : MultiGraph (Fin 2 ⊕ V) E0)
    (Dr : OrderedBoundaryDrawing G) {h : ℕ} (hdeg : ∀ i, G.degree (.inl i) = h) (hh : h % ordLAt pf c = 0) :
    ∃ F : 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶
        real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (carW (wT sortL [false, false])),
      toFM F = drawnTabAt pf c (envOf L) G ∧
        F ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (carW (wT sortL [false, false])) := by
  set P := ordRepAt pf c (envOf L) with hP'
  have hH : ∀ col, star (P.H col col) * P.H col col = 1 :=
    H_unit_rep Lf hr he hcl hph (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)
  -- the drawn table is a generated state of the sweep of the two sorts
  have hprim : ∀ (g : Gen) (adj : Bool), flat ((g.srcA adj).length + (g.tgtA adj).length) 0 (sigmaA P g adj) ∈
      palPrims P (wT sortL ((g.srcA adj).reverse ++ g.tgtA adj)) := fun g adj => ⟨g, adj, rfl, rfl⟩
  have h0 : SymPlGH.Decision.Diagram.wsize (sz2 (qRAt pf c)) (.empty : Word (Bool ⊕ Empty)) = qRAt pf c ^ 0 := by
    simp [SymPlGH.Decision.Diagram.wsize]
  have hcupPh : ∀ s, LitF (sz2 (qRAt pf c)) (cupBase P) .empty (wT sortL [s, s]) 0 2 (cupT P s) := fun s =>
    ⟨h0, wsize_wT (fun _ => rfl) [s, s], LitGen.base ⟨s, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
  have hcup' : ∀ s, LitF (sz2 (qRAt pf c)) (BaseP (cupBase P) (palPrims P)) .empty (wT sortL [s, s]) 0 2 (cupT P s) :=
    fun s => ⟨h0, wsize_wT (fun _ => rfl) [s, s], LitGen.base (Or.inl ⟨s, Or.inl ⟨rfl, rfl, rfl⟩⟩)⟩
  have hσ' : ∀ (g : Gen) (adj : Bool), LitF (sz2 (qRAt pf c)) (BaseP (cupBase P) (palPrims P)) .empty
      (wT sortL ((g.srcA adj).reverse ++ g.tgtA adj)) 0 ((g.srcA adj).length + (g.tgtA adj).length)
      (sigmaA P g adj) := fun g adj =>
    litF_cast ⟨h0, wsize_wT (fun _ => rfl) _, LitGen.base (Or.inr ⟨rfl, by simpa using hprim g adj⟩)⟩ rfl (by simp)
  have hdraw := drawn_conj_litFAt pf Lf hL hr hc he hcl hph (lt := sortL) (fun _ => rfl) hcup' hσ' G Dr hdeg hh
  have hboxP : ∀ W, ∀ p ∈ palPrims P W, Boxed (SymPlGH.Decision.Diagram.wsize (sz2 (qRAt pf c)) W) 1 p := by
    rintro W p ⟨g, adj, rfl, rfl⟩
    rw [wsize_wT (fun _ => rfl), show (1 : ℕ) = qRAt pf c ^ 0 from (pow_zero _).symm]
    simpa using boxed_flat (C := ordColAt pf c) _ 0 (sigmaA P g adj)
  have hadj : ∀ W, ∀ p ∈ palPrims P W, GenL (sz2 (qRAt pf c)) (LPh (sz2 (qRAt pf c)) (cupBase P))
      (primsOn (sz2 (qRAt pf c)) (palPrims P)) W .empty (fadj (SymPlGH.Decision.Diagram.wsize (sz2 (qRAt pf c)) W) 1 p) := by
    rintro W p ⟨g, adj, rfl, rfl⟩
    exact palette_hadj (fun _ => rfl) P hH (cupBase P) hcupPh (palPrims P) hprim g adj
  obtain ⟨⟨F₂, hF₂, hF₂v⟩, -⟩ := genL_of_litGen (cupBase P) (palPrims P) (cupBase_sym P) (cupBase_boxed P)
    hboxP hadj hdraw.2.2
  -- its encoding is a generated state of the sweep of the carrier
  have hcapE : ∀ s, carEnc (qRAt pf c) J Jp (wT sortL [s, s]) .empty
      (fadj (qRAt pf c ^ 2) 1 (flat (C := ordColAt pf c) 2 0 (cupT P s))) =
        ((v : ℂ) ^ nX .empty * ((v : ℂ))⁻¹ ^ nX (wT sortL [s, s]))⁻¹ •
          fadj (wsD (sz1 (qRAt pf c)) (carW (wT sortL [s, s]))) (wsD (sz1 (qRAt pf c)) (carW .empty))
            (carEnc (qRAt pf c) J Jp .empty (wT sortL [s, s]) (flat (C := ordColAt pf c) 2 0 (cupT P s))) := by
    intro s
    have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
    have e := carEnc_adj hJ hv hJp .empty (wT sortL [s, s]) (flat (C := ordColAt pf c) 2 0 (cupT P s))
    rw [wsize_wT (fun _ => rfl)] at e
    have hc0 : ((v : ℂ) ^ nX .empty * ((v : ℂ))⁻¹ ^ nX (wT sortL [s, s])) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hv') (pow_ne_zero _ (inv_ne_zero hv'))
    rw [e, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rfl
  -- the encodings of the cups and caps of the two sorts are generated maps of the sweep of the carrier
  have hbase : ∀ X Y t, cupBase P X Y t → GenL (sz1 (qRAt pf c)) (LPh (sz1 (qRAt pf c)) basePh)
      (primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (carW X) (carW Y) (carEnc (qRAt pf c) J Jp X Y t) := by
    rintro X Y t ⟨s, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · cases s
      · exact genL_of_ph basePh _ hbox hcupA
      · refine genL_prim_mem (boxed_carEnc .empty _ _) (Or.inl ⟨wT sortL [true, true], rfl, _, ?_, rfl⟩)
        exact ⟨.id true, false, rfl, by rw [sigmaA_id]; rfl⟩
    · rw [hcapE s]
      cases s
      · exact genL_of_ph basePh _ hbox (LitGen.smul _ (LitGen.adjoint hcupA))
      · exact GenL.smul _ (genL_capX P hbox hcupA)
  have hPh : ∀ {U V : Word (Bool ⊕ Empty)} (f : real (letterOn (Bool ⊕ Empty) (sz2 (qRAt pf c))) U ⟶
      real (letterOn (Bool ⊕ Empty) (sz2 (qRAt pf c))) V), LPh (sz2 (qRAt pf c)) (cupBase P) f →
      GenL (sz1 (qRAt pf c)) (LPh (sz1 (qRAt pf c)) basePh) (primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (carW U) (carW V)
        (carEnc (qRAt pf c) J Jp U V (toFM f)) := fun f hf =>
    (genL_carEnc hJ hJpb hv hJp hpj hbox (cupBase_boxed P) (cupBase_sym P) hbase hP hf).1
  have hpr : ∀ W t, t ∈ palPrims P W → carEnc (qRAt pf c) J Jp .empty W t ∈ primX P J Jp (carW W) :=
    fun W t ht => Or.inl ⟨W, rfl, t, ht, rfl⟩
  obtain ⟨F, hF, hFv⟩ := genS_carEnc hJpb hpj hPh hpr hF₂
  have hb₂ : Boxed (qRAt pf c ^ 2) 1 (toFM F₂) := by
    have := boxed_toFM F₂
    rwa [osize_real, osize_unit, wsize_wT (fun _ => rfl)] at this
  refine ⟨F, ?_, ?_⟩
  · exact hFv.trans ((carEnc_AA hb₂).trans hF₂v)
  · have hleaf' : ∀ X, ∀ σ ∈ primsOn (sz1 (qRAt pf c)) (primX P J Jp) X,
        σ ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u X := by
      intro X σ hσ
      rcases (hσ : toFM σ ∈ primX P J Jp X) with h | ⟨rfl, h⟩
      · exact hleaf X σ h
      · have hb : Boxed (osize (real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) carXX))
            (osize (𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))))) (toFM σ) := boxed_toFM σ
        rw [h] at hb
        rw [toFM_injective (h.trans (toFM_ofFMOn_of_boxed hb).symm)]
        exact hcapX
    have hs := genS_state_mem (prims := primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (wordClosed_LPh basePh) hF
    exact map_span_mem LinearMap.id (fun x hx => rows_containment (LPh (sz1 (qRAt pf c)) basePh) Du
      (primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (wordClosed_LPh basePh) hcap hempty hleaf' hjoin hbend hx) hs

/-! ### From the certificate -/

/-- Two assignments giving the same well-defined values to all entries of a `q × q` code give the
    same value data. -/
theorem valData_agree {c : SheetCode} {q : ℕ} {y y' : ℕ → ℝ} (hr : c.rows = q)
    (hag : ∀ x z : Fin q, NumC.Good y (c.entry x z) ∧ NumC.Good y' (c.entry x z) ∧
      NumC.val y (c.entry x z) = NumC.val y' (c.entry x z) ∧ NumC.val y (c.entry x z) ≠ 0)
    (hpos : 0 < c.rows) : valData c y = valData c y' := by
  have hH : ∀ C C' : Fin (nCls c), NumC.val y (hN c C C') = NumC.val y' (hN c C C') :=
    fun C C' => hN_agree hr hag C.isLt C'.isLt
  funext a
  unfold valData
  congr 1
  · funext C C'; simp only [NumC.val_npow, hH]
  · funext C; simp only [mN, NumC.val_conj, NumC.val_npow, hH]
  · funext n C; simp only [wN, NumC.val_mul, NumC.val_npow, hH, momN_agree hr hag hpos]

/-- The flat matrix of maps as a linear map. -/
def toFML {Λ : Type} {F : Alphabet Λ} (X Y : Obj F) : (X ⟶ Y) →ₗ[ℂ] FM where
  toFun := toFM
  map_add' := toFM_add
  map_smul' := toFM_smul

/-- **The row data of a passing certificate** (Section 43, read from the identities of the shape, with
the decoding of the intertwining form, the word lemma of Lemma 43.2 and the span of the listed terms at the
tested words): an encoding `J : X → A A` with left inverse `J⁺ = v J^†`, and in the word category of all matrices
on the carrier, physical literals containing the encoded cup of `A` and `J J⁺`, the coordinate dual of the
carrier, leaves passing the empty, leaf (at the encoded primitive states and the bent self-pairing of `X`), join
and bend rows, and every physical map after a leaf, landing on `A A`, has its flat matrix in the span of the
decoded test values. -/
def OrdCertRowsAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2) : Prop :=
  ∀ (q : ℕ) (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (s : Shape) (L : List ℝ)
    (A : ℕ → FM) (M : Model s A) (Dt : M.WData),
    Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → Described c (.ordinary P) L →
    rowsValid (ordDataAt pf more hmore) c s = true → s.Lits L A → s.Extra A → s.ActionChecks A →
    s.SymChecks A → Dt.Matches → M.ListedChecksAt Dt → ∀ [NeZero (nCls c)],
    ∃ (J Jp : FM) (v : ℝ) (_ : v ≠ 0) (_ : Boxed (qRAt pf c * qRAt pf c) (qRAt pf c) J) (_ : Boxed (qRAt pf c) (qRAt pf c * qRAt pf c) Jp)
      (_ : Jp = (v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) J) (_ : fmul (qRAt pf c) (qRAt pf c * qRAt pf c) (qRAt pf c) Jp J = fid (qRAt pf c))
      (basePh : Word (Unit ⊕ Empty) → Word (Unit ⊕ Empty) → FM → Prop)
      (_ : ∀ X Y t, basePh X Y t → Boxed (wsD (sz1 (qRAt pf c)) Y) (wsD (sz1 (qRAt pf c)) X) t)
      (_ : LitGen (sz1 (qRAt pf c)) basePh .empty (carW (wT sortL [false, false]))
        (carEnc (qRAt pf c) J Jp .empty (wT sortL [false, false])
          (flat (C := ordColAt pf c) 2 0 (cupT (ordRepAt pf c (envOf L)) false))))
      (_ : LitGen (sz1 (qRAt pf c)) basePh (carW (.letter (.inl true))) (carW (.letter (.inl true)))
        (fmul (qRAt pf c * qRAt pf c) (qRAt pf c) (qRAt pf c * qRAt pf c) J Jp))
      (ι : Type) (T : ι → Word (Unit ⊕ Empty))
      (u : ∀ a, 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶
        real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (T a))
      (Du : LetterDuals (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))))
      (_ : ∀ y, LPh (sz1 (qRAt pf c)) basePh (U := .tensor (.letter (Du.dual y)) (.letter y)) (V := .empty)
        (Du.cap y))
      (_ : 𝟙 (𝟙_ _) ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u .empty)
      (_ : ∀ X, ∀ σ ∈ primsOn (sz1 (qRAt pf c)) (primEnc (ordRepAt pf c (envOf L)) J Jp) X,
        σ ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u X)
      (_ : (ofFMOn (capXVal (Col := ordColAt pf c) (carEnc (qRAt pf c) J Jp .empty (wT sortL [true, true])
          (flat (C := ordColAt pf c) 2 0 (cupT (ordRepAt pf c (envOf L)) true)))) :
          𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) carXX) ∈
        RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u carXX)
      (_ : ∀ b c', (λ_ (𝟙_ _)).inv ≫ (u b ⊗ₘ u c') ∈
        RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (.tensor (T b) (T c')))
      (_ : ∀ y a, Du.cup y ≫ (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) y ◁
        ((λ_ ((letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (Du.dual y))).inv ≫
          u a ▷ (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (Du.dual y)) ∈
        RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (.tensor (.letter y) (.tensor (T a) (.letter (Du.dual y))))),
      ∀ a (B : real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (T a) ⟶
          real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (carW (wT sortL [false, false]))),
        LPh (sz1 (qRAt pf c)) basePh B → toFM (u a ≫ B) ∈ Submodule.span ℂ (testSpan M (rowsTests (ordDataAt pf more hmore) c s))

/-- `OrdCertRowsAt` at the period of the procedure. -/
abbrev OrdCertRows := @OrdCertRowsAt codePeriod

/-- **The row containment from the row data of the certificate.** -/
theorem ordRowContainment_ofAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2)
    (hCR : OrdCertRowsAt pf more hmore) : OrdRowContainmentAt pf more hmore := by
  intro q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck _ V E _ _ G h hG hdeg hh
  classical
  obtain ⟨Dr⟩ := hG
  have hCR' := hCR q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck
  obtain ⟨J, Jp, w, hw, hJ, hJpb, hJp, hpj, basePh, hbox, hcupA, hP, ι, T, u, Du, hcap, hempty, hleaf, hcapX,
    hjoin, hbend, hdec⟩ := hCR'
  have Lf := Classical.choice hS
  obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
    fun x y => he' x y
  have hq : 0 < q := by
    obtain ⟨x, -⟩ := SymPlGH.Decision.Branch.exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
    exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hag : ∀ x z : Fin q, NumC.Good (envOf L) (c.entry x z) ∧ NumC.Good (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) = NumC.val (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) ≠ 0 := by
    intro x z
    have h1 := hD.2 x z
    have h2 := he x z
    refine ⟨h1.1, h2.1, h1.2.symm.trans h2.2, ?_⟩
    rw [← h1.2]
    exact D_ne Lf.toPeriodicLift x z
  have hvd : ordRepAt pf c (envOf L) = ordRepAt pf c (envOf L') := by
    show (repData fun t : Fin (ordDegAt pf c) => valData c (envOf L) (ordExpAt pf c t)) = _
    rw [valData_agree hr hag (hr ▸ hq)]
  rw [hvd] at hcupA hleaf hcapX
  have hF := drawn_mem_rowSpanAt pf Lf.toPeriodicLift hL' hr hc he Lf.class_eq.symm Lf.phase_eq.symm
    hw hJ hJpb hJp hpj basePh hbox hcupA hP T u Du hcap hempty hleaf hcapX hjoin hbend G Dr hdeg hh
  obtain ⟨F, hFv, hFmem⟩ := hF
  rw [drawnTab_agreeAt pf hr hag (hr ▸ hq) G, ← hFv]
  have hmem := map_span_mem (toFML _ _) (Q := Submodule.span ℂ (testSpan M (rowsTests (ordDataAt pf more hmore) c s)))
    (fun x hx => by obtain ⟨a, B, hB, rfl⟩ := hx; exact hdec a B hB) hFmem
  exact hmem

/-- `ordRowContainment_ofAt` at the period of the procedure. -/
theorem ordRowContainment_of (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2)
    (hCR : OrdCertRows more hmore) : OrdRowContainment more hmore :=
  ordRowContainment_ofAt codePeriod (more := more) (hmore := hmore) (hCR := hCR)

/-- **Soundness of the ordinary branch with a nonzero odd moment from the row data of passing
certificates** (Theorem 43.4). -/
theorem ordOdd_branchSound_of_rowsAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2)
    (spec : Branch → BranchSpec) (hspec : spec .ordinaryOdd = rowsSpec (ordDataAt pf more hmore))
    (hCR : OrdCertRowsAt pf more hmore) : BranchSound SymPlGH.Decision.Branch.branchOf spec .ordinaryOdd :=
  ordOdd_branchSoundAt pf more hmore spec hspec (ordRowContainment_ofAt pf more hmore hCR)

end SymPlGH.Decision.Compile.Bal.OrdPal
