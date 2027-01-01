module

public import SymPlGH.Even.Direct.Route.RouteOkSegTr
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIParts

/-!
# The ok fibres of the transports of the walk at the parts of the further definitions

Lemma 14.36, with the quotient lemma (Lemma 12.4).

When the definitions of the fold are the fibres `F` followed by the six parts of the further definitions, the third
    the
supports of the bent strips (`stripSupFrProgram`) and the fourth the ok fibres of the transports (`okSegProgram`), the ok fibres
of a transport of the walk at the index read off the start of the fourth part and the place of the token among the
transport tokens are the fibres of the directions passing the read table (`routeOkSeg_hFO_parts`): the base and the
supports of the bent strips are the starts of the fourth and the third part (`restBaseProgram`), and the supports of the
ok fibres lie before the fourth part (`stripSupFr_jB_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Words

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ textLabelCount (C.datum f conj))
  (hrL : ∀ a, readers a ≤ textLabelCount (C.datum f conj)) (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  (wsOf : MacroState → WordProgram) (cOf : MacroState → CExpr (C₀.datum f conj).signature)
  {Context : Type} (st : Context → MacroState)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
      M τ
    X Asel Φ words op hop couponOutL carries island)
  (harity : ∀ x, textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
      (CExpr.selectOf X (RW x).ws (RW x).hE) j)
  (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
  (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
  {r₀ : ℕ}


set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞" => fun x => textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf
  (st x)
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd
    hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj))
    hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj))
    hrd
  hrL M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The visible classes of the reached pairs of the route. -/
local notation "𝒱" => (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL

variable (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1) (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
  (lab : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀) (pre : Context → FoldDefs r₀)
  (idxIn idxOut : Context → ℕ → Fin M.blocks → Fin (𝒱).classes → ℕ)

set_option hygiene false in
/-- The visited nodes of the walk at the tuples of the route. -/
local notation "𝕌" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
  (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
  (textLabelCount (C.datum f conj))


section OkSegment

variable {E : Type} {eE : BitEncoding E} (eH : BitEncoding (Equiv.Perm V)) {A' : Type} {eA' : BitEncoding A'}
  (toksP : Program E (List A') eE (listBitEncoding eA'))
  (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE CompileProg.NB) CompileProg.NB)
  (jBP ℓP : Program (E × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eE) CompileProg.NB)
  (frP : Program (E × ℕ) (ℕ × ℕ × Equiv.Perm V × Equiv.Perm V) (prodBitEncoding eE CompileProg.NB) (tokFrameBits eH))
  (okvProgram : Program (E × ((ℕ × ℕ × Equiv.Perm V × Equiv.Perm V) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eE) CompileProg.BB)
  (eOf : Context → E) (b₀ : Context → ℕ) {nP : ℕ} (dS : ℕ)

variable (enc : Fin (nP + 1) → Fin r₀) (pre₀ rest : Context → FoldDefs r₀) (trLabel : ℕ)
  (mT : Context → CExpr (C₀.datum f conj).signature → ℕ)
  (okT : ∀ x (v₁ : 𝕌 x), Fin M.blocks → Fin (mT x v₁.node) → Fin nP → Prop)
  (dirv : ∀ x, (𝕌 x) → Fin M.blocks → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Fin (nP + 1))
  (dirT : (x : Context) → ℕ → ℕ → (Fin (𝔞 x) → Fin q) → Fin (nP + 1))



/-- **The ok fibres of a transport of the walk at the parts of the further definitions** (Lemma 14.36; the
hypothesis `hFO` of the leaves of the fold on a domain `Dz`): when the definitions are the fibres `F` and the six
    parts,
the third the supports of the bent strips (`stripSupFrProgram`) and the fourth the ok fibres (`okSegProgram`), the ok fibre of a
transport of the walk after the start of the fourth part is the set of the tuples of `Dz` at which the direction of
the bent strip is the value and the read table passes at a reached column, when the root token of the transport is a
transport token passing the test (`htok`, `htrP`) whose frame carries the right lift of the transport (`hfr`), the
    test
of the read table is read there (`hokv`), the direction `dirV` at the token is that of the walk (`hdirv`), and at the
transport tokens the labels read the directions (`hlab`) and the directions are defined exactly at the columns reached
at the lift of the frame (`hdir`); the fibres `F` have the length read by `L₀`. -/
theorem routeOkSeg_hFO_parts (trProgram : Program (E × ℕ) Bool (prodBitEncoding eE CompileProg.NB) CompileProg.BB)
    (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
    (L₀ : Program E ℕ eE CompileProg.NB) (F : Context → FoldDefs r₀)
    (p₀ p₁ p₄ p₅ : Program E (FoldDefs r₀) eE (SymPlGH.Evaluation.Summation.foldDefsBits r₀))
    (dirV : (x : Context) → ℕ → ℕ → (Fin (𝔞 x) → Fin q) → Fin (nP + 1))
    (hpre : ∀ x, pre x = F x ++ (restListProgram [p₀, p₁,
      stripSupFrProgram eH (routeLiftedU C f conj s C₀) M toksP tagP dS frP trProgram,
      okSegProgram eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS
        (restBaseProgram L₀ [p₀, p₁] 2)) ℓP frP okvProgram, p₄, p₅]).run (eOf x))
    (hF : ∀ x, (F x).length = L₀.run (eOf x))
    (htok : ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' →
          EvenProg.rootAt t v₁.node < (toksP.run (eOf x)).length ∧ tagP.run (eOf x, EvenProg.rootAt t v₁.node) = 2)
    (hfr : ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ z, Dz x z →
          ∃ off σ, frP.run (eOf x, EvenProg.rootAt t v₁.node) = (EvenProg.rootAt t v₁.node, off, v₁.ρ, σ))
    (hokv : ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ off σ col a b,
          okvProgram.run (eOf x, ((EvenProg.rootAt t v₁.node, off, v₁.ρ, σ), (col, a, b))) =
            decide (∃ (hc : col < M.blocks) (hb : b < nP), (routeLiftedU C f conj s C₀).Reached M v₁.ρ ⟨col, hc⟩ ∧
              ∃ h : a < mT x v₁.node, okT x v₁ ⟨col, hc⟩ ⟨a, h⟩ ⟨b, hb⟩))
    (htrP : ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' →
          trProgram.run (eOf x, EvenProg.rootAt t v₁.node) = true)
    (hdirv : ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ (col : Fin M.blocks) z,
          Dz x z → dirV x (EvenProg.rootAt t v₁.node) col z = dirv x v₁ col ((𝕔 x) z))
    (henc : Function.Injective enc)
    (hlab : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (eOf x), trProgram.run (eOf x, t) = true → ∀ col < M.blocks, ∀ a < dS,
      ∀ z, Dz x z → dirV x t col z ≠ Fin.last _ → lab x (ℓP.run (eOf x, (t, (col, a)))) z = enc (dirV x t col z))
    (hdir : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (eOf x), trProgram.run (eOf x, t) = true → ∀ (col : Fin M.blocks) z,
      Dz x z → (dirV x t col z ≠ Fin.last _ ↔
        (routeLiftedU C f conj s C₀).Reached M (frP.run (eOf x, t)).2.2.1 col)) :
    ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' →
        ∀ (col : Fin M.blocks) (a : Fin dS) (b : Fin nP) z, Dz x z →
          (FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x)
              ((restBaseProgram L₀ [p₀, p₁, stripSupFrProgram eH (routeLiftedU C f conj s C₀) M toksP tagP dS frP trProgram,
                okSegProgram eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS
                  (restBaseProgram L₀ [p₀, p₁] 2)) ℓP frP okvProgram, p₄, p₅] 3).run (eOf x) +
                (trIdxProgram toksP tagP).run (eOf x, EvenProg.rootAt t v₁.node) * (M.blocks * dS * nP) +
                (((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ))) z ↔
            dirv x v₁ col ((𝕔 x) z) = b.castSucc ∧ ((routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
              ∃ h : a.val < mT x v₁.node, okT x v₁ col ⟨a, h⟩ b)) := by
  intro x v₁ t hv p p' hn col a b z hz
  have hsplit : pre x = (F x ++ (p₀.run (eOf x) ++ (p₁.run (eOf x) ++ (stripSupFrProgram (r := r₀) eH (routeLiftedU C f
      conj s C₀) M toksP tagP dS frP trProgram).run (eOf x)))) ++
      ((okSegProgram eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS (restBaseProgram
          L₀ [p₀, p₁] 2)) ℓP frP okvProgram).run (eOf x) ++ (p₄.run (eOf x) ++ p₅.run (eOf x))) := by
    rw [hpre x, restListProgram_run_six]
    simp only [List.append_assoc]
  have hsplitS : pre x = (F x ++ (p₀.run (eOf x) ++ p₁.run (eOf x))) ++ ((stripSupFrProgram (r := r₀) eH (routeLiftedU C
      f conj s C₀) M toksP tagP dS frP trProgram).run (eOf x) ++
      ((okSegProgram eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS (restBaseProgram
          L₀ [p₀, p₁] 2)) ℓP frP okvProgram).run (eOf x) ++ (p₄.run (eOf x) ++ p₅.run (eOf x)))) := by
    rw [hpre x, restListProgram_run_six]
    simp only [List.append_assoc]
  have hb₁ : (restBaseProgram L₀ [p₀, p₁] 2).run (eOf x) = (F x ++ (p₀.run (eOf x) ++ p₁.run (eOf x))).length := by
    rw [restBaseProgram_run_two, ← hF x]
    simp only [List.length_append]
  have hb₀ : (restBaseProgram L₀ [p₀, p₁, stripSupFrProgram (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP tagP dS frP trProgram,
      okSegProgram eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS (restBaseProgram L₀
          [p₀, p₁] 2)) ℓP frP okvProgram, p₄, p₅] 3).run (eOf x) =
      (F x ++ (p₀.run (eOf x) ++ (p₁.run (eOf x) ++ (stripSupFrProgram (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP
          tagP dS frP trProgram).run (eOf x)))).length := by
    rw [restBaseProgram_run, ← hF x]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append]
  obtain ⟨hlt, htag⟩ := htok x v₁ t hv hn
  have ht : EvenProg.rootAt t v₁.node ∈ (trToksProgram toksP tagP).run (eOf x) := by
    rw [trToksProgram_run]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true htag⟩
  have htr := htrP x v₁ t hv hn
  obtain ⟨off, σ, hf⟩ := hfr x v₁ t hv hn z hz
  have hsupp := stripSupFr_hsupp (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP tagP dS frP trProgram (Dz x) (lab x)
    (restBaseProgram L₀ [p₀, p₁] 2) (eOf x) (F x ++ (p₀.run (eOf x) ++ p₁.run (eOf x)))
    ((okSegProgram eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS (restBaseProgram L₀
        [p₀, p₁] 2)) ℓP frP okvProgram).run (eOf x) ++ (p₄.run (eOf x) ++ p₅.run (eOf x))) hb₁ (dirV x) (hdir x) _ ht col
            col.2 a a.2
  rw [← hsplitS, hsplit] at hsupp
  have hjB : (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS (restBaseProgram L₀ [p₀, p₁] 2)).run (eOf x,
      (EvenProg.rootAt t v₁.node, ((col : ℕ), (a : ℕ)))) <
      (F x ++ (p₀.run (eOf x) ++ (p₁.run (eOf x) ++ (stripSupFrProgram (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP
          tagP dS frP trProgram).run (eOf x)))).length := by
    have h := stripSupFr_jB_lt (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP tagP dS frP trProgram (restBaseProgram L₀ [p₀,
        p₁] 2) (eOf x)
      _ ht col col.2 a a.2
    rw [hb₁] at h
    simp only [List.length_append] at h ⊢
    omega
  have key := foldRel_okSegP_tok eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP
      M.blocks dS (restBaseProgram L₀ [p₀, p₁] 2)) ℓP frP okvProgram (dom := Dz x) (lab := lab x)
    (fun t col z => dirTr trProgram (eOf x) (dirV x) t col z) (fun _ _ => False) (eOf x)
    (F x ++ (p₀.run (eOf x) ++ (p₁.run (eOf x) ++ (stripSupFrProgram (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP
        tagP dS frP trProgram).run (eOf x)))) (p₄.run (eOf x) ++ p₅.run (eOf x)) ht col.2
    a.2 b hjB henc
    (fun z' hz' hne => dirTr_lab (trProgram := trProgram) (lab := lab x) (eOf x) (dirV x) enc _ _ col z'
      (fun htr' hne' => hlab x _ ht htr' col col.2 a a.2 z' hz' hne') hne) hsupp z
  have hidx : (restBaseProgram L₀ [p₀, p₁, stripSupFrProgram (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP tagP dS frP trProgram,
      okSegProgram eH enc toksP tagP M.blocks dS (SymPlGH.Evaluation.Odd.Record.jBP toksP tagP M.blocks dS (restBaseProgram L₀
          [p₀, p₁] 2)) ℓP frP okvProgram, p₄, p₅] 3).run (eOf x) +
      (trIdxProgram toksP tagP).run (eOf x, EvenProg.rootAt t v₁.node) * (M.blocks * dS * nP) +
      (((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ)) =
      (F x ++ (p₀.run (eOf x) ++ (p₁.run (eOf x) ++ (stripSupFrProgram (r := r₀) eH (routeLiftedU C f conj s C₀) M toksP
          tagP dS frP trProgram).run (eOf x)))).length +
        ((trIdxProgram toksP tagP).run (eOf x, EvenProg.rootAt t v₁.node) * (M.blocks * dS) +
          ((col : ℕ) * dS + (a : ℕ))) * nP + (b : ℕ) := by
    rw [hb₀]
    ring
  rw [hidx, hsplit, key, okvAt, hf, hokv x v₁ t hv hn, decide_eq_true_iff]
  have hd : dirTr trProgram (eOf x) (dirV x) (EvenProg.rootAt t v₁.node) col z = dirv x v₁ col ((𝕔 x) z) := by
    rw [dirTr, if_pos htr]
    exact hdirv x v₁ t hv hn col z hz
  rw [hd]
  constructor
  · rintro ⟨-, hd', hc, hb, hR, h, hok⟩
    exact ⟨hd', hR, h, hok⟩
  · rintro ⟨hd', hR, h, hok⟩
    exact ⟨hz, hd', col.2, b.2, hR, h, hok⟩

end OkSegment

end Words

end SymPlGH.Record.Direct
