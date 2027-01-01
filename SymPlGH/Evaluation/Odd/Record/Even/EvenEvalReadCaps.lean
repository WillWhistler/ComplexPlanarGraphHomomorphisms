module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups
public import SymPlGH.Even.Direct.WordCapAppend

/-!
# The genuine caps of words read at their input, node by node

Lemma 14.23 (Lemma 14.37: genuine cups and caps carry no positions; a cap is
read at its input), Lemma 14.37.

The read cap of a word `w` is a layer of readers on `wᵛ w` followed by its genuine cap (`readCap`). At a
concatenation `x y` it has the value at the unit of the read cap of `x` inserted between `yᵛ` and `y`,
followed by the read cap of `y` (`readCapSplit`, `unitOf_readCapSplit`), at the same slots. Its full row is
the composite step of the rows of the identities of `yᵛ` and `y` beside the read cap of `x`, and of the read
cap of `y` (`readCapStep`, `readCapStep_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])

/-- **The read cap of a concatenation, split at the concatenation**: the read cap of `x` inserted between
`yᵛ` and `y`, then the read cap of `y`. -/
def readCapSplit (x y : Word) : OExpr S ((WordNode.dualWord (x ++ y) ++ (x ++ y)).map lo) [] :=
  castSource (wordCapSplit_source lo x y)
    (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.id ((WordNode.dualWord y).map lo)) (readCap lo letterCap x))
        (SymPlGH.Evaluation.Odd.Record.Expr.id (y.map lo)))
      (castSource (wordCapSplit_mid lo y).symm (readCap lo letterCap y)))

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  readsOn readsPos wordCap wordCapSplit wordCapSplit_source wordCapSplit_mid readCap readCapSplit dualLetter capRep)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

namespace RecordDatum

variable (laws) in
/-- **The split of a read cap in the opened calculus**: the cap `C` of `x` inserted between `yᵛ` and `y`
after the reader layer on `yᵛ · xᵛ x · y` is the reader layer on `yᵛ · y` after the read cap of `x` so
inserted, at the same slots. -/
theorem readCapSplit_core (lyv Lx ly : List (Fin R.letters)) (C : R.OMap Lx []) (hC : R.OBimod laws C)
    (P Py px : ℕ → ℕ)
    (hP : R.Agree ((lyv ++ Lx) ++ ly) P (R.appendPos (lyv ++ Lx) (R.appendPos lyv Py px)
      (fun k => Py (k + lyv.length)))) :
    ocomp laws (otensor laws (otensor laws (oid laws lyv) C) (oid laws ly))
        (oreadsAt laws ((lyv ++ Lx) ++ ly) P) =
      ocomp laws (oreadsAt laws ((lyv ++ []) ++ ly) Py)
        (otensor laws (otensor laws (oid laws lyv) (ocomp laws C (oreadsAt laws Lx px))) (oid laws ly)) := by
  have hPy : R.Agree ((lyv ++ []) ++ ly) Py (R.appendPos (lyv ++ []) (R.appendPos lyv Py (fun _ => 0))
      (fun k => Py (k + (lyv ++ []).length))) := by
    intro k _
    simp only [RecordDatum.appendPos, List.append_nil]
    by_cases h : k < lyv.length
    · simp [h]
    · simp only [h, ↓reduceIte]
      congr 1
      omega
  rw [oreadsAt_congr laws _ hP, oreadsAt_congr laws _ hPy, oreadsAt_append, oreadsAt_append, oreadsAt_append,
    oreadsAt_append, oreadsAt_nil]
  have bRy := obimod_oreadsAt laws lyv Py
  have bRx := obimod_oreadsAt laws Lx px
  have bRy2 := obimod_oreadsAt laws ly (fun k => Py (k + lyv.length))
  have e1 : (fun k => Py (k + (lyv ++ []).length)) = fun k => Py (k + lyv.length) := by
    simp only [List.append_nil]
  rw [e1]
  have bCR := obimod_ocomp hC bRx
  rw [otensor_ocomp laws _ _ _ _ (olin_otensor bRy.2.2 bRx.2.2) (leftComm_oid laws ly),
    otensor_ocomp laws _ _ _ _ bRy.2.2 hC.2.1, ocomp_oid_left laws _ bRy.1, ocomp_oid_left laws _ bRy2.1,
    otensor_ocomp laws _ _ _ _ (olin_otensor (olin_oid (laws := laws) lyv) bCR.2.2) bRy2.2.1,
    otensor_ocomp laws _ _ _ _ (olin_oid (laws := laws) lyv) (leftComm_oid laws []), ocomp_oid_right,
    ocomp_oid_right, ocomp_oid_left laws _ bCR.1]

variable (laws) in
/-- **The split of a read cap at a concatenation, at the unit** (Section 14). -/
theorem unitOf_readCapSplit {lyv Lx ly L Ly : List (Fin R.letters)} (hL : (lyv ++ Lx) ++ ly = L)
    (hs : (lyv ++ []) ++ ly = Ly) (C : OExpr R.signature L []) (Cx : OExpr R.signature Lx [])
    (Cy : OExpr R.signature Ly []) (hFC : Forced R laws C) (hFx : Forced R laws Cx) (hFy : Forced R laws Cy)
    (hv : Expr.value R.letterDim R.signatureMat C = Expr.value R.letterDim R.signatureMat
      (castSource hL (Expr.comp (Expr.tensor (Expr.tensor (Expr.id lyv) Cx) (Expr.id ly)) (castSource hs.symm Cy))))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (readsOn (S := R.signature) L) C))
    (hc : R.ConsistentNode laws (Expr.comp (readsOn L) C) ℓ)
    (ℓS : Expr.Labels R.Perms R.readerCount (castSource hL (Expr.comp (Expr.tensor (Expr.tensor (Expr.id lyv)
      (Expr.comp (readsOn (S := R.signature) Lx) Cx)) (Expr.id ly))
        (castSource hs.symm (Expr.comp (readsOn (S := R.signature) Ly) Cy)))))
    (hcS : R.ConsistentNode laws (castSource hL (Expr.comp (Expr.tensor (Expr.tensor (Expr.id lyv)
      (Expr.comp (readsOn (S := R.signature) Lx) Cx)) (Expr.id ly))
        (castSource hs.symm (Expr.comp (readsOn (S := R.signature) Ly) Cy)))) ℓS)
    (px : ℕ → ℕ)
    (hpos : ∀ (ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id lyv)
        (Expr.comp (readsOn (S := R.signature) Lx) Cx)) (Expr.id ly))
          (castSource hs.symm (Expr.comp (readsOn (S := R.signature) Ly) Cy)))), HEq ℓS ℓB →
      readsPos Lx ℓB.2.1.2.1.2.2.2.1 = px ∧
      ∀ ℓY : Expr.Labels R.Perms R.readerCount (Expr.comp (readsOn (S := R.signature) Ly) Cy), HEq ℓB.2.2 ℓY →
        R.Agree L (readsPos L ℓ.2.1) (R.appendPos (lyv ++ Lx) (R.appendPos lyv (readsPos Ly ℓY.2.1) px)
          (fun k => readsPos Ly ℓY.2.1 (k + lyv.length)))) :
    R.unitOf laws (Expr.comp (readsOn L) C) ℓ = R.unitOf laws (castSource hL (Expr.comp (Expr.tensor
      (Expr.tensor (Expr.id lyv) (Expr.comp (readsOn (S := R.signature) Lx) Cx)) (Expr.id ly))
        (castSource hs.symm (Expr.comp (readsOn (S := R.signature) Ly) Cy)))) ℓS := by
  subst hL hs
  obtain ⟨hpx, hP⟩ := hpos ℓS HEq.rfl
  have hP' := hP ℓS.2.2 HEq.rfl
  subst hpx
  have hcB : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id lyv)
      (Expr.comp (readsOn (S := R.signature) Lx) Cx)) (Expr.id ly))
        (Expr.comp (readsOn (S := R.signature) ((lyv ++ []) ++ ly)) Cy)) ℓS := hcS
  have hF0 : Forced R laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) lyv) Cx)
      (Expr.id ly)) Cy) := ⟨⟨⟨trivial, hFx⟩, trivial⟩, hFy⟩
  obtain ⟨ℓ0, hc0⟩ := exists_consistent_forced (laws := laws) _ hF0
  have eC : R.termOf laws C ℓ.2.2 = R.termOf laws (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) lyv) Cx) (Expr.id ly)) Cy) ℓ0 :=
    eq_of_atUnit laws (R.term_leftLinear laws _ _) (R.term_leftLinear laws _ _)
      (unitOf_eq_of_value hFC hF0 hc.2.1 hc0 hv)
  have ex : ℓ0.2.1.2.1.2.2 = ℓS.2.1.2.1.2.2.2.2 :=
    SymPlGH.Record.Direct.forced_unique _ hFx _ _ hc0.1.1.2.1 hcB.1.1.2.1.2.1
  have ey : ℓ0.2.2 = ℓS.2.2.2.2 := SymPlGH.Record.Direct.forced_unique _ hFy _ _ hc0.2.1 hcB.2.1.2.1
  change atUnit _ (R.termOf laws (Expr.comp (readsOn _) C) ℓ) = atUnit _ (R.termOf laws (Expr.comp
    (Expr.tensor (Expr.tensor (Expr.id lyv) (Expr.comp (readsOn (S := R.signature) Lx) Cx)) (Expr.id ly))
      (Expr.comp (readsOn (S := R.signature) ((lyv ++ []) ++ ly)) Cy)) ℓS)
  congr 1
  rw [termOf_comp_of laws _ _ ℓ hc, termOf_readsOn_of laws _ _ hc.1, eC, termOf_comp_of laws _ _ ℓ0 hc0,
    termOf_tensor_of laws _ _ _ hc0.1, termOf_tensor_of laws _ _ _ hc0.1.1, termOf_id_of laws _ _ hc0.1.1.1,
    termOf_id_of laws _ _ hc0.1.2.1,
    termOf_comp_of laws (Expr.tensor (Expr.tensor (Expr.id lyv) (Expr.comp (readsOn (S := R.signature) Lx) Cx))
      (Expr.id ly)) (Expr.comp (readsOn (S := R.signature) ((lyv ++ []) ++ ly)) Cy) ℓS hcB,
    termOf_tensor_of laws _ _ _ hcB.1, termOf_tensor_of laws _ _ _ hcB.1.1, termOf_id_of laws _ _ hcB.1.1.1,
    termOf_id_of laws _ _ hcB.1.2.1, termOf_comp_of laws _ _ _ hcB.1.1.2.1,
    termOf_readsOn_of laws _ _ hcB.1.1.2.1.1, termOf_comp_of laws _ _ _ hcB.2.1,
    termOf_readsOn_of laws _ _ hcB.2.1.1, ex, ey, ← ocomp_assoc, ← ocomp_assoc,
    readCapSplit_core laws lyv Lx ly _ (obimod_termOf laws (leftComm_termOf_forced laws Cx _ hFx hcB.1.1.2.1.2.1))
      _ _ _ hP']

end RecordDatum

section CapFacts

variable (lo : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])

/-- The genuine cap of a word is forced when those of its letters are. -/
theorem forced_wordCap_of (hF : ∀ a, Forced R laws (letterCap a)) :
    ∀ w : Word, Forced R laws (wordCap lo letterCap w)
  | [] => trivial
  | a :: w => by
    rw [SymPlGH.Record.Direct.wordCap, SymPlGH.Record.Direct.forced_castSource]
    exact ⟨⟨⟨trivial, hF a⟩, trivial⟩, (SymPlGH.Record.Direct.forced_castSource _ _).mpr (forced_wordCap_of hF w)⟩

/-- **The genuine cap of a word is a line expression** exactly when the caps of its letters are. -/
theorem lineExpr_wordCap : ∀ w : Word, LineExpr M (wordCap lo letterCap w) ↔ ∀ a ∈ w, LineExpr M (letterCap a)
  | [] => by simp [SymPlGH.Record.Direct.wordCap, LineExpr, WordNode.dualWord]
  | a :: w => by
    rw [SymPlGH.Record.Direct.wordCap, lineExpr_castSource']
    change (((∀ b ∈ (WordNode.dualWord w).map lo, M.isLine b) ∧ LineExpr M (letterCap a)) ∧
      (∀ b ∈ w.map lo, M.isLine b)) ∧ LineExpr M (castSource _ (wordCap lo letterCap w)) ↔ _
    rw [lineExpr_castSource', lineExpr_wordCap w]
    constructor
    · rintro ⟨⟨⟨_, ha⟩, _⟩, hw⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hw b hb
    · intro h
      refine ⟨⟨⟨fun b hb => ?_, h a List.mem_cons_self⟩, fun b hb => ?_⟩, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
      · obtain ⟨c, hc, rfl⟩ := mem_dualWord_map lo w b hb
        exact (LineExpr.letters (h c (List.mem_cons_of_mem _ hc))).1 _ (by simp)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        exact (LineExpr.letters (h c (List.mem_cons_of_mem _ hc))).1 _ (by simp)

/-- **The read cap of a word is a line expression** exactly when the caps of its letters are. -/
theorem lineExpr_readCap (w : Word) : LineExpr M (readCap lo letterCap w) ↔ ∀ a ∈ w, LineExpr M (letterCap a) := by
  change (LineExpr M (readsOn (S := R.signature) _) ∧ LineExpr M (wordCap lo letterCap w)) ↔ _
  rw [lineExpr_wordCap, lineExpr_readsOn]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun b hb => ?_, h⟩
    exact (LineExpr.letters (lineExpr_wordCap lo letterCap w |>.mpr h)).1 b hb

variable (hF : ∀ a, Forced R laws (letterCap a))

/-- **The labels of a read cap at the slots of a selected word.** -/
def readCapLabels (w : Word) (s : SelWord R) (hs : SelWord.letters s = (WordNode.dualWord w ++ w).map lo) :
    Expr.Labels R.Perms R.readerCount (readCap lo letterCap w) :=
  ((1 : R.Perms), RecordDatum.readsLabelsOf _ s hs,
    (exists_consistent_forced (laws := laws) _ (forced_wordCap_of lo letterCap hF w)).choose)

/-- The read cap labels of a word are consistent. -/
theorem consistent_readCapLabels (w : Word) (s : SelWord R)
    (hs : SelWord.letters s = (WordNode.dualWord w ++ w).map lo) :
    R.ConsistentNode laws (readCap lo letterCap w) (readCapLabels lo letterCap hF w s hs) := by
  have hcap := (exists_consistent_forced (laws := laws) _ (forced_wordCap_of lo letterCap hF w)).choose_spec
  have hr := RecordDatum.consistent_readsLabelsOf (laws := laws) _ s hs
  refine ⟨hr, hcap, ?_⟩
  change (1 : R.Perms) = R.topLabel (wordCap lo letterCap w)
      (exists_consistent_forced (laws := laws) _ (forced_wordCap_of lo letterCap hF w)).choose *
    R.topLabel (readsOn (S := R.signature) _) (RecordDatum.readsLabelsOf _ s hs)
  rw [SymPlGH.Record.Direct.readsOn_topLabel _ _ hr, topLabel_forced _ _ (forced_wordCap_of lo letterCap hF w) hcap,
    one_mul]

include hF in
/-- A consistent read cap has top label `1`. -/
theorem topLabel_readCap (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCap lo letterCap w))
    (hc : R.ConsistentNode laws (readCap lo letterCap w) ℓ) : R.topLabel (readCap lo letterCap w) ℓ = 1 := by
  change ℓ.1 = 1
  rw [hc.2.2, SymPlGH.Record.Direct.readsOn_topLabel _ _ hc.1,
    topLabel_forced _ _ (forced_wordCap_of lo letterCap hF w) hc.2.1, one_mul]

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- Every map into the empty word keeps the selected parts. -/
theorem keepsSel_nil_target {u : List (Fin R.letters)} (e : Expr R.signature u []) : KeepsSel laws couponOut e := by
  intro ℓ su _ _
  unfold RecordDatum.SelMap
  rw [show R.selAt laws [] (R.posOf (outSel couponOut e ℓ su)) = 1 from rfl, Matrix.one_mul]

/-- **A read cap keeps the selected parts.** -/
theorem keepsSel_readCap
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (w : Word) :
    KeepsSel laws couponOut (readCap lo letterCap w) :=
  keepsSel_comp couponLetters (keepsSel_of_isReads couponLetters _ (isReads_readsOn _)) (keepsSel_nil_target _)

/-- The output selected word of a map into the empty word is empty. -/
theorem outSel_nil_target
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u : List (Fin R.letters)} (e : Expr R.signature u []) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (su : SelWord R) (hsu : su.letters = u) : outSel couponOut e ℓ su = [] :=
  List.map_eq_nil_iff.mp (letters_outSel couponLetters e ℓ su hsu)

end CapFacts

/-! ## The split step of a read cap -/

section CapStep

variable (lo : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
  (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **An entry function represents the read cap of a word** at every consistent labelling, twist, input
selected word and representation of the slots of its reader layer. -/
def ReadCapRep (F : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M) (w : Word) : Prop :=
  LineExpr M (readCap lo letterCap w) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount (readCap lo letterCap w))
    (h h' : R.Perms), R.ConsistentNode laws (readCap lo letterCap w) ℓ → h' = h → ∀ (σ : A.Sel) (su : SelWord R),
    A.den σ = su → ∀ (eu : su.letters = (WordNode.dualWord w ++ w).map lo) (τ : A.Sel),
    A.den τ = outSel couponOut (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map lo)) ℓ.2.1 su →
    ∀ (sv : SelWord R) (ev : sv.letters = []) (col : Fin M.blocks),
    sv = outSel couponOut (readCap lo letterCap w) ℓ (SelWord.move h' su) →
    T.Represents (F h σ τ col) (W.fullRowOf hsize (readCap lo letterCap w) ℓ h' su sv eu ev col)

/-- The representation of a read cap is invariant under an equality of words. -/
theorem ReadCapRep.congr {F : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry} {W : WordLines M} {w w' : Word}
    (hw : w = w') (h : ReadCapRep (laws := laws) (hsize := hsize) lo letterCap A T couponOut F W w') :
    ReadCapRep (laws := laws) (hsize := hsize) lo letterCap A T couponOut F W w := by
  subst hw; exact h

/-- **The entry of the read cap of a concatenation** `x y` (`|x| = nx`, `|y| = ny`) at the input `σ` and the
slots `τ` of `yᵛ · xᵛ x · y`: the composite step of the identities of `yᵛ` and `y` beside the read cap of `x`,
and of the read cap of `y` at the slots of `yᵛ y`. -/
def readCapStep (nx ny : ℕ) (FX FY : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry)
    (idy idyv : R.Perms → A.Sel → Fin M.blocks → T.Entry) (h : R.Perms) (σ τ : A.Sel) (col : Fin M.blocks) :
    T.Entry :=
  T.compE
    (T.tensE (fun c₁ => T.tensE (fun c₂ => idyv h (A.take ny (A.take (ny + (nx + nx)) σ)) c₂)
        (FX h (A.drop ny (A.take (ny + (nx + nx)) σ)) (A.take (nx + nx) (A.drop ny τ)) c₁))
      (idy h (A.drop (ny + (nx + nx)) σ) col))
    (fun c' => FY 1 (A.cat (A.take ny (A.move h σ)) (A.drop (ny + (nx + nx)) (A.move h σ)))
      (A.cat (A.take ny τ) (A.drop (ny + (nx + nx)) τ)) c')

variable {lo letterCap A T couponOut}

/-- **The split step represents the read cap of a concatenation** (Section 14). -/
theorem readCapStep_rep (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hF : ∀ a, Forced R laws (letterCap a))
    (caps : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCap a) (capRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (x y : Word) {FX FY : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry}
    {idy idyv : R.Perms → A.Sel → Fin M.blocks → T.Entry}
    (hFX : ReadCapRep (laws := laws) (hsize := hsize) lo letterCap A T couponOut FX W x)
    (hFY : ReadCapRep (laws := laws) (hsize := hsize) lo letterCap A T couponOut FY W y)
    (hidy : IdRep A T idy W (y.map lo)) (hidyv : IdRep A T idyv W ((WordNode.dualWord y).map lo)) :
    ReadCapRep (laws := laws) (hsize := hsize) lo letterCap A T couponOut
      (readCapStep A T x.length y.length FX FY idy idyv) W (x ++ y) := by
  intro hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
  subst h'
  have hL := wordCapSplit_source lo x y
  have hM := wordCapSplit_mid lo y
  -- the words and their lengths
  have ly' : ((WordNode.dualWord y).map lo).length = y.length := by simp [SymPlGH.Record.Direct.length_dualWord]
  have lx' : ((WordNode.dualWord x ++ x).map lo).length = x.length + x.length := by
    simp [SymPlGH.Record.Direct.length_dualWord]
  obtain ⟨t1, t2, t3⟩ := take_drop_split3 ((WordNode.dualWord y).map lo) ((WordNode.dualWord x ++ x).map lo) (y.map lo)
  rw [ly'] at t1
  rw [ly', lx'] at t2 t3
  -- the slot word and its three parts
  obtain ⟨s, hsdef⟩ : ∃ s, s = A.den τ := ⟨_, rfl⟩
  have hsl : SelWord.letters s = ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) ++ y.map lo := by
    rw [hsdef, hτ, letters_outSel couponLetters _ ℓ.2.1 su eu, hL]
  have hsy1 : SelWord.letters (s.take y.length) = (WordNode.dualWord y).map lo := by
    rw [SelWord.letters_take, hsl, t1]
  have hsx : SelWord.letters ((s.drop y.length).take (x.length + x.length)) = (WordNode.dualWord x ++ x).map lo := by
    rw [SelWord.letters_take, SelWord.letters_drop, hsl, t2]
  have hsy2 : SelWord.letters (s.drop (y.length + (x.length + x.length))) = y.map lo := by
    rw [SelWord.letters_drop, hsl, t3]
  have hsplit : s = (s.take y.length ++ (s.drop y.length).take (x.length + x.length)) ++
      s.drop (y.length + (x.length + x.length)) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hsyy : SelWord.letters (s.take y.length ++ s.drop (y.length + (x.length + x.length))) =
      (WordNode.dualWord y ++ y).map lo := by
    rw [SelWord.letters_append, hsy1, hsy2, List.map_append]
  -- the input word and its parts
  have hsuL : SelWord.letters su = ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) ++ y.map lo :=
    eu.trans hL.symm
  have lsu1 : (su.take y.length).length = y.length := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, SelWord.letters_take, hsuL, t1, ly']
  -- line expressions
  have hlc := (lineExpr_readCap lo letterCap (x ++ y)).mp hl
  have hlx : LineExpr M (readCap lo letterCap x) :=
    (lineExpr_readCap lo letterCap x).mpr fun a ha => hlc a (List.mem_append_left _ ha)
  have hly : LineExpr M (readCap lo letterCap y) :=
    (lineExpr_readCap lo letterCap y).mpr fun a ha => hlc a (List.mem_append_right _ ha)
  have liny : ∀ b ∈ y.map lo, M.isLine b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (LineExpr.letters (hlc a (List.mem_append_right _ ha))).1 _ (by simp)
  have linyv : ∀ b ∈ (WordNode.dualWord y).map lo, M.isLine b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_dualWord_map lo y b hb
    exact (LineExpr.letters (hlc a (List.mem_append_right _ ha))).1 _ (by simp)
  -- the labels of the split
  let ℓx := readCapLabels (laws := laws) lo letterCap hF x _ hsx
  have hcx : R.ConsistentNode laws (readCap lo letterCap x) ℓx := consistent_readCapLabels lo letterCap hF x _ hsx
  let ℓy := readCapLabels (laws := laws) lo letterCap hF y _ hsyy
  have hcy : R.ConsistentNode laws (readCap lo letterCap y) ℓy := consistent_readCapLabels lo letterCap hF y _ hsyy
  have topx : R.topLabel (readCap lo letterCap x) ℓx = 1 := topLabel_readCap lo letterCap hF x ℓx hcx
  let ℓT : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap x)) (Expr.id (y.map lo))) :=
    ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓx), (1 : R.Perms))
  have hcT1 : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
      (readCap lo letterCap x)) ℓT.2.1 :=
    ⟨rfl, hcx, by change (1 : R.Perms) = 1 * R.topLabel (readCap lo letterCap x) ℓx; rw [topx, one_mul]⟩
  have hcT : R.ConsistentNode laws (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap x)) (Expr.id (y.map lo))) ℓT :=
    ⟨hcT1, rfl, by change (1 : R.Perms) = 1 * 1; rw [one_mul]⟩
  obtain ⟨ℓY', hqY, hcYi⟩ := castSource_labels_rev (laws := laws) hM.symm _ ℓy
  obtain ⟨ℓY0, hqY0, houtY0, _, htopY0⟩ := castSource_labels (laws := laws) (couponOut := couponOut) hM.symm _ ℓY'
  have eY0 : ℓY0 = ℓy := eq_of_heq (hqY0.symm.trans hqY)
  subst eY0
  let ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap x)) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) := ((1 : R.Perms), ℓT, ℓY')
  have hcB : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap x)) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) ℓB := by
    refine ⟨hcT, hcYi.mpr hcy, ?_⟩
    change (1 : R.Perms) = R.topLabel _ ℓY' * 1
    rw [htopY0, topLabel_readCap lo letterCap hF y _ hcy, one_mul]
  obtain ⟨ℓS, hqS, hcSi⟩ := castSource_labels_rev (laws := laws) hL _ ℓB
  have hcS := hcSi.mpr hcB
  have hposL : readsPos _ ℓ.2.1 = R.posOf s := by
    rw [hsdef, hτ]
    exact RecordDatum.readsPos_eq_posOf couponOut _ ℓ.2.1 _ eu
  have hU : R.unitOf laws (readCap lo letterCap (x ++ y)) ℓ = R.unitOf laws (readCapSplit lo letterCap x y) ℓS := by
    refine RecordDatum.unitOf_readCapSplit laws hL hM (wordCap lo letterCap (x ++ y))
      (wordCap lo letterCap x) (wordCap lo letterCap y) (forced_wordCap_of lo letterCap hF _)
      (forced_wordCap_of lo letterCap hF _) (forced_wordCap_of lo letterCap hF _)
      (SymPlGH.Record.Direct.value_wordCap_append caps x y) ℓ hc ℓS hcS
      (R.posOf ((s.drop y.length).take (x.length + x.length))) ?_
    intro ℓB' hq
    have e : ℓB' = ℓB := eq_of_heq (hq.symm.trans hqS)
    subst e
    refine ⟨?_, fun ℓY2 hq2 => ?_⟩
    · exact (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsx) _ hsx).trans
        (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsx _ hsx])
    · have e2 : ℓY2 = ℓy := eq_of_heq (hq2.symm.trans hqY)
      subst e2
      have hposY : readsPos ((WordNode.dualWord y ++ y).map lo) (RecordDatum.readsLabelsOf _ _ hsyy) =
          R.posOf (s.take y.length ++ s.drop (y.length + (x.length + x.length))) :=
        (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsyy) _ hsyy).trans
          (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsyy _ hsyy])
      change R.Agree _ (readsPos _ ℓ.2.1) (R.appendPos _ (R.appendPos _
        (readsPos ((WordNode.dualWord y ++ y).map lo) (RecordDatum.readsLabelsOf _ _ hsyy)) _)
        (fun k => readsPos ((WordNode.dualWord y ++ y).map lo) (RecordDatum.readsLabelsOf _ _ hsyy)
          (k + ((WordNode.dualWord y).map lo).length)))
      rw [hposL, hposY]
      intro k _
      have e3 := appendPos_reassoc ((WordNode.dualWord y).map lo) ((WordNode.dualWord x ++ x).map lo)
        (R.posOf (s.take y.length)) (R.posOf ((s.drop y.length).take (x.length + x.length)))
        (R.posOf (s.drop (y.length + (x.length + x.length))))
      rw [posOf_append, hsy1]
      rw [← e3, ← hsy1, ← hsx, ← SelWord.letters_append, ← posOf_append, ← posOf_append, ← hsplit]
  rw [W.fullRowOf_congr hsize hU]
  rw [show W.fullRowOf hsize (readCapSplit lo letterCap x y) ℓS h su sv eu ev col = _ from
    W.fullRowOf_cast_source hsize hL _ ℓB ℓS hqS h su sv eu ev col]
  -- the output selected words
  have hu : SelWord.letters (SelWord.move h su) =
      ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) ++ y.map lo := by
    rw [SelWord.letters_move, hsuL]
  have hx0 : ∀ v : SelWord R, SelWord.letters v = (WordNode.dualWord x ++ x).map lo →
      outSel couponOut (readCap lo letterCap x) ℓx v = [] :=
    fun v hv => outSel_nil_target couponLetters _ _ v hv
  have hmid : ∀ u : SelWord R, SelWord.letters u =
      ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) ++ y.map lo →
      outSel couponOut (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
        (readCap lo letterCap x)) (Expr.id (y.map lo))) ℓT u =
        u.take y.length ++ u.drop (y.length + (x.length + x.length)) := by
    intro u hu'
    have l1 : SelWord.letters
        (((u.take ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length)).drop
        ((WordNode.dualWord y).map lo).length) = (WordNode.dualWord x ++ x).map lo := by
      rw [SelWord.letters_drop, SelWord.letters_take, hu', List.take_left' rfl, List.drop_left' rfl]
    change (outSel couponOut (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (1 : R.Perms)
        (SelWord.move (R.topLabel (readCap lo letterCap x) ℓx)
          ((SelWord.move (1 : R.Perms) (u.take ((WordNode.dualWord y).map lo ++
            (WordNode.dualWord x ++ x).map lo).length)).take ((WordNode.dualWord y).map lo).length)) ++
        outSel couponOut (readCap lo letterCap x) ℓx
          ((SelWord.move (1 : R.Perms) (u.take ((WordNode.dualWord y).map lo ++
            (WordNode.dualWord x ++ x).map lo).length)).drop ((WordNode.dualWord y).map lo).length)) ++
      u.drop ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length = _
    rw [topx, SelWord.move_one, SelWord.move_one, hx0 _ l1]
    simp [ly', outSel, List.take_take, SymPlGH.Record.Direct.length_dualWord]
  have hsvB : sv = outSel couponOut (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap x)) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) ℓB (SelWord.move h su) := by
    rw [List.map_eq_nil_iff.mp ev, outSel_nil_target couponLetters _ _ _ hu]
  rw [W.fullRowOf_sv_congr _ ℓB h su hsvB _ _ col]
  -- keeping the selected parts and lines
  have ksT1 := keepsSel_tensor couponLetters
    (keepsSel_id (laws := laws) (couponOut := couponOut) ((WordNode.dualWord y).map lo))
    (keepsSel_readCap lo letterCap (couponOut := couponOut) (laws := laws) couponLetters x)
  have ksT := keepsSel_tensor couponLetters ksT1 (keepsSel_id (laws := laws) (couponOut := couponOut) (y.map lo))
  have ksY' := (keepsSel_castSource hM.symm _).mpr
    (keepsSel_readCap lo letterCap (couponOut := couponOut) (laws := laws) couponLetters y)
  have ksB := keepsSel_comp couponLetters ksT ksY'
  have hlT1 : LineExpr M (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
      (readCap lo letterCap x)) := ⟨linyv, hlx⟩
  have hlT : LineExpr M (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo))
      (readCap lo letterCap x)) (Expr.id (y.map lo))) := ⟨hlT1, liny⟩
  have hlB : LineExpr M (Expr.comp (Expr.tensor (Expr.tensor
      (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap x)) (Expr.id (y.map lo)))
      (castSource hM.symm (readCap lo letterCap y))) := ⟨hlT, (lineExpr_castSource' _ _).mpr hly⟩
  have hσm : A.den (A.move h σ) = SelWord.move h su := by rw [A.den_move, hσ]
  unfold readCapStep
  refine compE_rep W T couponLetters _ _ ℓB hcB ksT ksY' hlB h su (eu.trans hL.symm) _ col
    (hbank _ ℓB h su _ _ _ col hcB ksB hlB rfl) _ _ ?_ ?_
  · intro em
    refine tensE_rep W T couponLetters _ _ ℓT hcT ksT1 (keepsSel_id _) hlT h su (eu.trans hL.symm) em col
      (hbank _ ℓT h su _ _ em col hcT ksT hlT rfl) _ _ ?_ ?_
    · intro e₁ f₁ c₁
      refine tensE_rep W T couponLetters _ _ ℓT.2.1 hcT1 (keepsSel_id _)
        (keepsSel_readCap lo letterCap (couponOut := couponOut) (laws := laws) couponLetters x) hlT1 _ _ e₁ f₁ c₁
        (hbank _ ℓT.2.1 _ _ _ e₁ f₁ c₁ hcT1 ksT1 hlT1 rfl) _ _ ?_ ?_
      · intro e₁' f₁' c₂
        refine hidyv linyv ℓT.2.1.2.1 h _ rfl ?_ _ _ ?_ e₁' _ f₁' c₂ rfl
        · change R.topLabel (readCap lo letterCap x) ℓx * ((1 : R.Perms) * h) = h
          rw [topx, one_mul, one_mul]
        · rw [A.den_take, A.den_take, hσ]
          simp [ly', SymPlGH.Record.Direct.length_dualWord]
      · intro e₂ f₂
        refine hFX hlx ℓx h _ hcx ?_ _ _ ?_ e₂ _ ?_ _ f₂ c₁ rfl
        · change (1 : R.Perms) * h = h
          rw [one_mul]
        · rw [A.den_drop, A.den_take, hσ]
          simp [ly', SymPlGH.Record.Direct.length_dualWord]
        · have hl2 : SelWord.letters (((su.take ((WordNode.dualWord y).map lo ++
              (WordNode.dualWord x ++ x).map lo).length)).drop ((WordNode.dualWord y).map lo).length) =
              (WordNode.dualWord x ++ x).map lo := by
            rw [SelWord.letters_drop, SelWord.letters_take, hsuL, List.take_left' rfl, List.drop_left' rfl]
          rw [A.den_take, A.den_drop, ← hsdef]
          exact (RecordDatum.outSel_readsLabelsOf couponOut _ _ hsx _ hl2).symm
    · intro e₂ f₂
      refine hidy liny ℓT.2.2 h h rfl rfl _ _ ?_ e₂ _ f₂ col rfl
      rw [A.den_drop, hσ]
      simp [ly', SymPlGH.Record.Direct.length_dualWord]
  · intro em c'
    erw [W.fullRowOf_cast_source hsize hM.symm _ ℓy ℓY' hqY 1 _ _ em _ c']
    have hTo : outSel couponOut (Expr.tensor (Expr.tensor
        (Expr.id (S := R.signature) ((WordNode.dualWord y).map lo)) (readCap lo letterCap x)) (Expr.id (y.map lo)))
        ℓB.2.1 (SelWord.move h su) =
        (SelWord.move h su).take y.length ++ (SelWord.move h su).drop (y.length + (x.length + x.length)) :=
      hmid _ hu
    have hTl : SelWord.letters ((SelWord.move h su).take y.length ++
        (SelWord.move h su).drop (y.length + (x.length + x.length))) = (WordNode.dualWord y ++ y).map lo := by
      rw [SelWord.letters_append, SelWord.letters_take, SelWord.letters_drop, hu, t1, t3, List.map_append]
    refine hFY hly ℓy 1 1 hcy rfl _ _ ?_ _ _ ?_ _ _ c' ?_
    · rw [A.den_cat, A.den_take, A.den_drop, hσm, hTo]
    · rw [A.den_cat, A.den_take, A.den_drop, ← hsdef, hTo]
      exact (RecordDatum.outSel_readsLabelsOf couponOut _ _ hsyy _ hTl).symm
    · rw [outSel_nil_target couponLetters _ _ _ hu, outSel_nil_target couponLetters _ _ _
        (by rw [SelWord.letters_move, hTo, hTl])]

end CapStep

/-! ## The read cap handle by word node -/

section CapHandle

variable (lo : Letter → Fin R.letters) (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
  (hF : ∀ a, Forced R laws (letterCap a))
  (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

open Classical in
/-- **The entry of the read cap of a word read through its expansion**, at the labelling with the slots of
the selected word `τ`. -/
def capFallback (w : Word) (h : R.Perms) (σ τ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  if hs : SelWord.letters (A.den τ) = (WordNode.dualWord w ++ w).map lo then
    T.evalE couponOut carries leaf (readCap lo letterCap w) (readCapLabels (laws := laws) lo letterCap hF w _ hs) h
      (A.den σ) col
  else none

/-- **The entry of the read cap of the port word at an address and orientation**, node by node
(Section 14): at a concatenation the split step of the read caps and identities of the two
parts (in the reversed order when read dually), at a dual the child in the other orientation, otherwise
through its expansion. -/
def readCapR (i : ℕ) (b : Bool) (h : R.Perms) (σ τ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match ws.getD i .empty with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            readCapStep A T (pw ws r true).length (pw ws l true).length
              (fun h' σ' τ' c' => readCapR r true h' σ' τ' c') (fun h' σ' τ' c' => readCapR l true h' σ' τ' c')
              (idH lo ws A T leaf l true) (idH lo ws A T leaf l false) h σ τ col
          else
            readCapStep A T (pw ws l false).length (pw ws r false).length
              (fun h' σ' τ' c' => readCapR l false h' σ' τ' c') (fun h' σ' τ' c' => readCapR r false h' σ' τ' c')
              (idH lo ws A T leaf r false) (idH lo ws A T leaf r true) h σ τ col
        else capFallback lo letterCap hF A T couponOut carries leaf (pw ws i b) h σ τ col
      else capFallback lo letterCap hF A T couponOut carries leaf (pw ws i b) h σ τ col
  | .dual j =>
      if _hj : j < i then readCapR j (!b) h σ τ col
      else capFallback lo letterCap hF A T couponOut carries leaf (pw ws i b) h σ τ col
  | _ => capFallback lo letterCap hF A T couponOut carries leaf (pw ws i b) h σ τ col
termination_by i
decreasing_by all_goals assumption

variable {lo letterCap hF ws A T couponOut carries leaf}

/-- The genuine cap of a word has the selected nodes when those of its letters have. -/
theorem selNodes_wordCap (hsel : ∀ a, Expr.SelNodes carries (letterCap a)) :
    ∀ w : Word, Expr.SelNodes carries (wordCap lo letterCap w)
  | [] => trivial
  | a :: w => by
    rw [SymPlGH.Record.Direct.wordCap, selNodes_castSource]
    exact Or.inr ⟨⟨⟨trivial, hsel a⟩, trivial⟩, (selNodes_castSource carries _ _).mpr (selNodes_wordCap hsel w)⟩

include hF in
/-- Two consistent labellings of a read cap with the same slots have the same value at the unit. -/
theorem unitOf_readCap_congr (w : Word) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (readCap lo letterCap w))
    (hc : R.ConsistentNode laws (readCap lo letterCap w) ℓ) (hc' : R.ConsistentNode laws (readCap lo letterCap w) ℓ')
    (hp : readsPos _ ℓ.2.1 = readsPos _ ℓ'.2.1) :
    R.unitOf laws (readCap lo letterCap w) ℓ = R.unitOf laws (readCap lo letterCap w) ℓ' := by
  change atUnit _ (R.termOf laws (Expr.comp (readsOn _) (wordCap lo letterCap w)) ℓ) =
    atUnit _ (R.termOf laws (Expr.comp (readsOn _) (wordCap lo letterCap w)) ℓ')
  rw [RecordDatum.termOf_comp_of laws _ _ ℓ hc, RecordDatum.termOf_comp_of laws _ _ ℓ' hc',
    RecordDatum.termOf_readsOn_of laws _ _ hc.1, RecordDatum.termOf_readsOn_of laws _ _ hc'.1, hp,
    SymPlGH.Record.Direct.forced_unique _ (forced_wordCap_of lo letterCap hF w) _ _ hc.2.1 hc'.2.1]

variable (hF) in
/-- **The read cap read through its expansion represents it** when the caps of the letters have the
selected nodes and the leaves represent their full rows at their output words on line letters. -/
theorem capFallback_rep_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hsel : ∀ a, Expr.SelNodes carries (letterCap a))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)) (w : Word) :
    ReadCapRep (laws := laws) (hsize := hsize) lo letterCap A T couponOut
      (capFallback lo letterCap hF A T couponOut carries leaf w) W w := by
  intro hl ℓ h h' hc hh σ su hσ eu τ hτ sv ev col hsv
  subst h'
  have hs : SelWord.letters (A.den τ) = (WordNode.dualWord w ++ w).map lo := by
    rw [hτ]; exact letters_outSel couponLetters _ ℓ.2.1 su eu
  unfold capFallback
  simp only [hs, ↓reduceDIte]
  have hc0 := consistent_readCapLabels lo letterCap hF w _ hs
  have hp : readsPos _ ℓ.2.1 = readsPos _ (readCapLabels (laws := laws) lo letterCap hF w _ hs).2.1 := by
    rw [RecordDatum.readsPos_eq_posOf couponOut _ ℓ.2.1 su eu]
    exact ((RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hs) _ hs).trans
      (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hs _ hs, hτ])).symm
  rw [W.fullRowOf_congr hsize (unitOf_readCap_congr (hF := hF) w ℓ _ hc hc0 hp), hσ]
  have hu : SelWord.letters (SelWord.move h su) = (WordNode.dualWord w ++ w).map lo := by
    rw [SelWord.letters_move, eu]
  exact EvenTables.evalE_spec_out W couponLetters couponSel hbank hleaf (readCap lo letterCap w) _
    (Or.inr ⟨selNodes_of_isReads carries _ (isReads_readsOn _), selNodes_wordCap hsel w⟩) hc0 hl h su eu sv
    (by rw [List.map_eq_nil_iff.mp ev, outSel_nil_target couponLetters _ _ _ hu]) ev col

end CapHandle

/-! ## The read caps over the datum -/

section CapDatum

open SymPlGH.Record.Direct (datumCap letterCapOf CapsGenuine)

variable (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))

/-- The cap of a letter over the datum is the identity pairing when the caps of the datum are. -/
theorem mapRep_letterCapOf (caps : CapsGenuine R) (a : Letter) :
    SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCapOf lo hdual a) (capRep 1) := by
  unfold letterCapOf
  rw [SymPlGH.Record.Direct.mapRep_castTarget, SymPlGH.Record.Direct.mapRep_castSource]
  exact SymPlGH.Record.Direct.mapRep_capCoupon R caps (lo a)

/-- The cap of a letter over the datum is forced. -/
theorem forced_letterCapOf (a : Letter) : Forced R laws (letterCapOf lo hdual a) := by
  unfold letterCapOf
  rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
  exact SymPlGH.Record.Direct.naturalCoupon_datumCap laws (lo a)

/-- **The cap of a letter over the datum has the selected nodes** when the cap coupons carry (their output
is empty, so they carry vacuously). -/
theorem selNodes_letterCapOf {carries : Fin R.signature.coupons → Bool} (hcarry : ∀ b, carries (datumCap R b) = true)
    (a : Letter) : Expr.SelNodes carries (letterCapOf lo hdual a) := by
  unfold letterCapOf
  rw [selNodes_castTarget, selNodes_castSource]
  exact hcarry (lo a)

end CapDatum

end SymPlGH.Evaluation.Odd.Record
