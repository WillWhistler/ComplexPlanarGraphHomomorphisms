module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLaws
public import SymPlGH.Paper.Section14RecordKitWhite
public import SymPlGH.Paper.Section14RecordKitGenClosure
public import SymPlGH.Decision.Even.Open.StateWLPStep

/-!
# The emission at the matrix of the datum: the data of the term (Lemma 14.11, (B2), (B5))

At the matrix of the datum the aligned form of the bigon is a one-term normal form `J(ω_B ⊗ ω_A)` of the content
(`formTerm`). The data of the move for this term (`routeLeafData`) are those of the proof of Lemma 14.11 (the folded
emission of the bank wire `M` of the side of the hub with the constant `c_M` of (B2), the fixed scalar `vacScalar M`,
and its listed decoder `routeDecoder`), on new names `n` for the legs of the decoder chosen by the state:

* the data satisfy `LeafTermOK` (`routeLeafData_ok`);
* the emitted vector of the record reads `c · L` (`routeLeafEmission_law`), and the readout of the record is the decoder
  of the data on a node of the program reading the dual of `M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-! ## The folded emission of a bank wire with its decoder -/

variable {X} in
/-- **(B2) for one bank wire, with its decoder**: the folded emission of the base vector of the bank wire type `b`
is the constant `c_b` of the kit times the decoder entries. -/
theorem foldedEmission_at {B : KitBlocks X} (V : KitBanks B) {s : Bool} {b : ℕ} (hb : b ∈ V.banks s) {d : ℕ}
    (hblk : B.block s d = b) (hlab : B.label s d = (routeExtraction X).vacDecoder (V.vacOf b)) :
    (kit B).decWord s d = [(b, true)] ∧ ∀ x < (kit B).q, ∀ a < (kit B).dim b,
      ∑ a' : Fin ((kit B).dim b), (kit B).pass s (b, false) x x a a'.val * V.vac (b, false) a'.val =
        (routeLetters X).K.complexEmbedding ((routeExtraction X).vacScale (V.vacOf b)) * (kit B).decEntry s d x [a] := by
  have hω := V.bankVac s b hb
  refine ⟨by simp [kit, hblk], fun x hx a ha => ?_⟩
  have hw := V.bankWord s b hb
  have ha' : a < (routeTable X (routeTyping X)).old.dim ((routeExtraction X).vacLetter (V.vacOf b)) := by
    have : a < (dimsOf (routeLetters X).dim (B.wl b)).prod := ha
    rw [hw] at this
    simp only [dimsOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    exact this
  have fold := (routeExtraction X).vacuumFold s (V.vacOf b) hω x hx a ha'
  have lhs : ∑ a' : Fin ((kit B).dim (b, false).1), (kit B).pass s (b, false) x x a a'.val * V.vac (b, false) a'.val =
      (routeLetters X).K.complexEmbedding (sumOver (routeLetters X).dim (B.wl b) fun z =>
        wordBlock (routeTable X (routeTyping X)).q ((routeLetters X).pass s) (B.wl b) x x
          (unflat (dimsOf (routeLetters X).dim (B.wl b)) a) z *
          (routeTable X (routeTyping X)).old.coupon (V.vacOf b) [] (B.wl b) z []) := by
    rw [map_sumOver, ← sum_whole_eq_sumOver (dimE := (routeLetters X).dim) (wl := B.wl) b]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [kit, wholeBlocks, Bool.false_eq_true, ↓reduceIte, KitBanks.vac, map_mul, map_wordBlock]
    rfl
  rw [show (kit B).dim b = (kit B).dim (b, false).1 from rfl, lhs, decEntry_eq, hblk, hlab]
  simp only [List.headD_cons]
  rw [hw]
  simp only [dimsOf, List.map_cons, List.map_nil, unflat_single, List.singleton_append]
  rw [← map_mul, ← fold]
  have e : ∀ a'' : ℕ, wordBlock (routeTable X (routeTyping X)).q ((routeLetters X).pass s)
      [((routeExtraction X).vacLetter (V.vacOf b), true)] x x [a] [a''] =
      (routeLetters X).pass s ((routeExtraction X).vacLetter (V.vacOf b), true) x x a a'' :=
    fun a'' => wordBlock_single (routeTable X (routeTyping X)).q _ _ hx _ _ _
  simp only [sumOver, e]
  rfl

variable {X} in
/-- **The listed decoder of a bank wire type** at the matrix of the datum (B2). -/
theorem routeDecoder_spec {s : Bool} {b : ℕ} (hb : routeBank X s b) :
    routeDecoder s b ∈ (routeBlocks X).decs s ∧ (routeBlocks X).block s (routeDecoder s b) = b ∧
      (routeBlocks X).label s (routeDecoder s b) = (routeExtraction X).vacDecoder ((routeBanks X).vacOf b) := by
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hb
  have hd : (bankBlock s ω) / 4 / 2 = ω := (bankBlock_digits s ω).2.1
  have hdec : routeDecoder s (bankBlock s ω) = 2 * ω + 1 := by simp only [routeDecoder, hd]
  rw [hdec]
  refine ⟨List.mem_append_right _ (List.mem_map_of_mem hω), ?_, ?_⟩
  · show (if (2 * ω + 1) % 2 = 0 then _ else _) = _
    rw [if_neg (by omega), show (2 * ω + 1) / 2 = ω by omega]
  · show (if (2 * ω + 1) % 2 = 0 then _ else _) = _
    rw [if_neg (by omega), show (2 * ω + 1) / 2 = ω by omega]
    show _ = (routeExtraction X).vacDecoder (bankBlock s ω / 4 / 2)
    rw [hd]

/-! ## The data of the term -/

/-- **The term of the aligned form of the bigon.** -/
def routeLeafTerm (r : Record) (d : ℕ) : NFTerm :=
  formTerm (recordKit X rk) (r.leafAligned (routeFormOps X rk) d).1 (recordKit X rk).wire
    (r.leafAligned (routeFormOps X rk) d).2

/-- The displacement wire of the side of the hub in the aligned form. -/
def routeLeafWire (r : Record) (d : ℕ) : Option ℕ :=
  (r.leafAligned (routeFormOps X rk) d).2.sideWire (r.hubSide d)

/-- **The data of the move for the term of the aligned form** (Lemma 14.11), on the new names `n` of the legs of the
decoder: the map `L` (the vacuum of the other side fed into `J`), the vacuum and the current of the side of the hub,
the constant `c_M` of (B2), the decoder entries, the listed decoder on `n` and the names. -/
def routeLeafData (r : Record) (d : ℕ) (n : List ℕ) :
    (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ :=
  ((if r.hubSide d then fun z m => sumOver (kit (routeBlocks X)).dim (routeLeafTerm X rk r d).A.toList fun a =>
        (routeLeafTerm X rk r d).J z (m ++ a) * vacProd (routeBanks X).vac (routeLeafTerm X rk r d).A.toList a
      else fun z m => sumOver (kit (routeBlocks X)).dim (routeLeafTerm X rk r d).B.toList fun b =>
        (routeLeafTerm X rk r d).J z (b ++ m) * vacProd (routeBanks X).vac (routeLeafTerm X rk r d).B.toList b),
    vacProd (routeBanks X).vac ((routeLeafWire X rk r d).map (recordKit X rk).wire).toList,
    ((routeLeafWire X rk r d).map (recordKit X rk).wire).toList,
    (routeLeafWire X rk r d).elim 1 (fun m => (recordKit X rk).const (vacScalar m)),
    (routeLeafWire X rk r d).elim (fun _ _ => 1)
      (fun m => (kit (routeBlocks X)).decEntry (r.hubSide d) (routeDecoder (r.hubSide d) m)),
    (routeLeafWire X rk r d).elim [] (fun m => [.decoder (routeDecoder (r.hubSide d) m) n]),
    (routeLeafWire X rk r d).elim [] (fun _ => n))

theorem option_toList_map {α β : Type} (f : α → β) (o : Option α) : (o.map f).toList = o.toList.map f := by
  cases o <;> rfl

variable {X rk}

/-- **The data of the term satisfy the clause of the move** (`LeafTermOK`, Lemma 14.11). -/
theorem routeLeafData_ok (PL : PassLaws (kit (routeBlocks X)) (routeBlocks X).letters) {r : Record} {d : ℕ}
    (hg : WlpGood r) (hf : r.FormSoundAt (recordKit X rk) (kit (routeBlocks X)) (r.bigonForm d))
    (hR : OptBank (routeBank X) true (r.bigonForm d).right) (hL : OptBank (routeBank X) false (r.bigonForm d).left)
    (hgen : routeGen X (nodeValue (recordKit X rk) r (r.bigonForm d).map))
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length) {R₁ Pu Y : Word}
    (hv : (nodeValue (recordKit X rk) r (r.bigonForm d).node).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hJ : (nodeValue (recordKit X rk) r (r.bigonForm d).map).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hQ : MagicBlocks.OnWord (routeBlocks X).letters (itemsString r.program ((r.bigonPre d).map r.wlpItemPair)))
    (hRY : R₁ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) = Pu ++ Y)
    (ltr : ℕ → Letter) (avoid u n : List ℕ) (hu : u.Nodup) (hn : (u ++ n).Nodup) (hfr : ∀ y ∈ avoid, y ∉ n)
    (hnl : n.map ltr = (((routeLeafWire X rk r d).map (recordKit X rk).wire).toList.map fun N => (N.1, !N.2))) :
    LeafTermOK (kit (routeBlocks X)) (routeBlocks X).decs (plane (routeBlocks X)) (routeBanks X).vac (r.hubSide d)
      ltr avoid u (Pu ++ Y) (routeLeafTerm X rk r d) (routeLeafData X rk r d n) := by
  have hMC : MapClosure (recordKit X rk).A.dim (routeBlocks X).letters (routeGen X) := by
    rw [recordKit_dim X rk]; exact routeGen_mapClosure X (routeBlocks X).letters
  obtain ⟨aS, aR, aL, aG, aJt, -, -, -⟩ := leafAligned_spec (recordKit_detachedLocal X rk) (recordKit_dim X rk) PL
    (routeFormOps X rk) hMC (fun s b h => routeBank_letters h) hg hf hR hL hgen hl₁ hv hJ hQ hRY
  set f₁ := (r.leafAligned (routeFormOps X rk) d).2 with hf₁
  set s₁ := (r.leafAligned (routeFormOps X rk) d).1 with hs₁
  set τ := routeLeafTerm X rk r d with hτ
  set J := nodeValue (recordKit X rk) s₁ f₁.map with hJdef
  have hτB : τ.B = f₁.right.map (recordKit X rk).wire := rfl
  have hτA : τ.A = f₁.left.map (recordKit X rk).wire := rfl
  have hτJ : τ.J = J.f := rfl
  have hword : τ.word = J.src := by
    rw [hJdef, aS.2.2.1, (vacBaseOf_shape (routeFormOps X rk) aR aL).2]
    simp only [NFTerm.word, hτB, hτA, option_toList_map, RecordKit.baseWordOf]
  have hnat : ∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
      τ.word (Pu ++ Y) τ.J := fun sh => by
    rw [hword, hτJ, ← aJt]; exact aS.2.2.2.2 sh
  have hgn : genMap (routeBlocks X) τ.word (Pu ++ Y) τ.J := by rw [hword, hτJ, ← aJt]; exact aG
  have hB : ∀ M ∈ τ.B, (routeBanks X).bank true M := by
    intro M hM
    rw [hτB] at hM
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hM
    exact ⟨rfl, aR b hb⟩
  have hA : ∀ M ∈ τ.A, (routeBanks X).bank false M := by
    intro M hM
    rw [hτA] at hM
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hM
    exact ⟨rfl, aL b hb⟩
  have wl := whiteLaws (routeBanks X)
  have emit0 : ∀ (h : Blocks ℂ) (x : ℕ) (m' : List ℕ), Valid (kit (routeBlocks X)).dim [] m' →
      sumOver (kit (routeBlocks X)).dim [] (fun m => wordBlock (kit (routeBlocks X)).q h [] x x m' m *
        vacProd (routeBanks X).vac [] m) = 1 * (fun _ _ => (1 : ℂ)) x m' := by
    intro h x m' vm'
    cases vm'
    simp [sumOver, wordBlock, vacProd]
  have hfold : ∀ (sd : Bool) (m : ℕ), routeBank X sd m →
      (kit (routeBlocks X)).decWord sd (routeDecoder sd m) = [(m, true)] ∧
      ∀ x < (kit (routeBlocks X)).q, ∀ a < (kit (routeBlocks X)).dim ((recordKit X rk).wire m).1,
        ∑ a' : Fin ((kit (routeBlocks X)).dim ((recordKit X rk).wire m).1),
          (kit (routeBlocks X)).pass sd ((recordKit X rk).wire m) x x a a'.val *
            (routeBanks X).vac ((recordKit X rk).wire m) a'.val =
          (recordKit X rk).const (vacScalar m) * (kit (routeBlocks X)).decEntry sd (routeDecoder sd m) x [a] := by
    intro sd m hm
    obtain ⟨-, hblk, hlab⟩ := routeDecoder_spec hm
    rw [recordConst_vac X rk m (routeBank_mem hm)]
    exact foldedEmission_at (routeBanks X) hm hblk hlab
  cases hs : r.hubSide d with
  | false =>
    have hw : routeLeafWire X rk r d = f₁.left := by simp only [routeLeafWire, hs, BVForm.sideWire]; rfl
    have natB : IsNaturalState (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass false)
        τ.B.toList (vacProd (routeBanks X).vac τ.B.toList) :=
      vacProd_natural (routeBanks X).vac τ.B fun N hN => by simpa using wl.vacOpp true N (hB N hN)
    have nat_l := isNaturalMap_feed τ.B.toList τ.A.toList (Pu ++ Y) τ.J (vacProd (routeBanks X).vac τ.B.toList)
      (hnat false) natB
    cases hm : f₁.left with
    | none =>
      have hτA' : τ.A = none := by rw [hτA, hm]; rfl
      have hd : routeLeafData X rk r d n = ((fun z m => sumOver (kit (routeBlocks X)).dim τ.B.toList fun b =>
          τ.J z (b ++ m) * vacProd (routeBanks X).vac τ.B.toList b), vacProd (routeBanks X).vac [], [], 1,
          fun _ _ => 1, [], []) := by
        simp only [routeLeafData, hs, hw, hm, Bool.false_eq_true, ite_false, Option.map_none, Option.toList_none,
          Option.elim_none]
        rfl
      rw [hd]
      refine ⟨fun z => ?_, ?_, fun x _ m' vm' => emit0 _ x m' vm', ?_, .inl ⟨rfl, rfl, fun _ _ => rfl⟩,
        by simpa using hu, by simp, rfl⟩
      · rw [NFTerm.state_feedA, hτA']; rfl
      · rw [hτA'] at nat_l; exact nat_l
      · have hE := wl.emitL (Pu ++ Y) τ hgn hB hA 1
        rw [hτA'] at hE
        exact hE
    | some m =>
      have hmB : routeBank X false m := aL m hm
      have hτA' : τ.A = some ((recordKit X rk).wire m) := by rw [hτA, hm]; rfl
      obtain ⟨hdw, hlaw⟩ := hfold false m hmB
      have hd : routeLeafData X rk r d n = ((fun z m => sumOver (kit (routeBlocks X)).dim τ.B.toList fun b =>
          τ.J z (b ++ m) * vacProd (routeBanks X).vac τ.B.toList b),
          vacProd (routeBanks X).vac [(recordKit X rk).wire m], [(recordKit X rk).wire m],
          (recordKit X rk).const (vacScalar m), (kit (routeBlocks X)).decEntry false (routeDecoder false m),
          [.decoder (routeDecoder false m) n], n) := by
        simp only [routeLeafData, hs, hw, hm, Bool.false_eq_true, ite_false, Option.map_some, Option.toList_some,
          Option.elim_some]
        rfl
      rw [hw, hm] at hnl
      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil] at hnl
      rw [hd]
      refine ⟨fun z => ?_, ?_, fun x hx m' vm' => emit_of_foldedEmission false _ _ _ _ hlaw x hx m' vm', ?_,
        .inr ⟨routeDecoder false m, (routeDecoder_spec hmB).1, rfl, ?_, fun _ _ => rfl⟩, hn, hfr, ?_⟩
      · rw [NFTerm.state_feedA, hτA']; rfl
      · rw [hτA'] at nat_l; exact nat_l
      · have hE := wl.emitL (Pu ++ Y) τ hgn hB hA ((recordKit X rk).const (vacScalar m))
        rw [hτA'] at hE
        exact hE
      · rw [hdw, hnl]; rfl
      · rw [hnl]; rfl
  | true =>
    have hw : routeLeafWire X rk r d = f₁.right := by simp only [routeLeafWire, hs, BVForm.sideWire]; rfl
    have natA : IsNaturalState (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass true)
        τ.A.toList (vacProd (routeBanks X).vac τ.A.toList) :=
      vacProd_natural (routeBanks X).vac τ.A fun N hN => by simpa using wl.vacOpp false N (hA N hN)
    have nat_l := isNaturalMap_feedRight τ.B.toList τ.A.toList (Pu ++ Y) τ.J (vacProd (routeBanks X).vac τ.A.toList)
      (hnat true) natA
    cases hm : f₁.right with
    | none =>
      have hτB' : τ.B = none := by rw [hτB, hm]; rfl
      have hd : routeLeafData X rk r d n = ((fun z m => sumOver (kit (routeBlocks X)).dim τ.A.toList fun a =>
          τ.J z (m ++ a) * vacProd (routeBanks X).vac τ.A.toList a), vacProd (routeBanks X).vac [], [], 1,
          fun _ _ => 1, [], []) := by
        simp only [routeLeafData, hs, hw, hm, ite_true, Option.map_none, Option.toList_none, Option.elim_none]
        rfl
      rw [hd]
      refine ⟨fun z => ?_, ?_, fun x _ m' vm' => emit0 _ x m' vm', ?_, .inl ⟨rfl, rfl, fun _ _ => rfl⟩,
        by simpa using hu, by simp, rfl⟩
      · rw [NFTerm.state_feedB, hτB']; rfl
      · rw [hτB'] at nat_l; exact nat_l
      · have hE := wl.emitR (Pu ++ Y) τ hgn hB hA 1
        rw [hτB'] at hE
        exact hE
    | some m =>
      have hmB : routeBank X true m := aR m hm
      have hτB' : τ.B = some ((recordKit X rk).wire m) := by rw [hτB, hm]; rfl
      obtain ⟨hdw, hlaw⟩ := hfold true m hmB
      have hd : routeLeafData X rk r d n = ((fun z m => sumOver (kit (routeBlocks X)).dim τ.A.toList fun a =>
          τ.J z (m ++ a) * vacProd (routeBanks X).vac τ.A.toList a),
          vacProd (routeBanks X).vac [(recordKit X rk).wire m], [(recordKit X rk).wire m],
          (recordKit X rk).const (vacScalar m), (kit (routeBlocks X)).decEntry true (routeDecoder true m),
          [.decoder (routeDecoder true m) n], n) := by
        simp only [routeLeafData, hs, hw, hm, ite_true, Option.map_some, Option.toList_some, Option.elim_some]
        rfl
      rw [hw, hm] at hnl
      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil] at hnl
      rw [hd]
      refine ⟨fun z => ?_, ?_, fun x hx m' vm' => emit_of_foldedEmission true _ _ _ _ hlaw x hx m' vm', ?_,
        .inr ⟨routeDecoder true m, (routeDecoder_spec hmB).1, rfl, ?_, fun _ _ => rfl⟩, hn, hfr, ?_⟩
      · rw [NFTerm.state_feedB, hτB']; rfl
      · rw [hτB'] at nat_l; exact nat_l
      · have hE := wl.emitR (Pu ++ Y) τ hgn hB hA ((recordKit X rk).const (vacScalar m))
        rw [hτB'] at hE
        exact hE
      · rw [hdw, hnl]; rfl
      · rw [hnl]; rfl


/-- The base vector of a bank wire type of the kit is the vacuum of its bank. -/
theorem recordKit_baseIsVac (N : ℕ) : BaseIsVac (recordKit X rk) (recordKit X rk).wire (routeBanks X).vac N :=
  ⟨rfl, rfl, fun a => by simp [recordKit]⟩

/-- **The emitted vector of the record reads `c · L`** at the matrix of the datum (Lemma 14.11, (B2), (B5)): the
program and the expressions of the emission refer backwards, the stored form of the emitted vector is sound with its
wires in the banks and a generated map, the readout of the record is the decoder of the data on a node reading the
dual of the current, the emitted vector reads the string `Y`, the dual of the current, then `U`, and at valid index
lists `a b u` it is `c · L(u a, b)`. -/
theorem routeLeafEmission_law (PL : PassLaws (kit (routeBlocks X)) (routeBlocks X).letters) {r : Record} {d : ℕ}
    (hg : WlpGood r) (hf : r.FormSoundAt (recordKit X rk) (kit (routeBlocks X)) (r.bigonForm d))
    (hR : OptBank (routeBank X) true (r.bigonForm d).right) (hL : OptBank (routeBank X) false (r.bigonForm d).left)
    (hgen : routeGen X (nodeValue (recordKit X rk) r (r.bigonForm d).map))
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length) {R₁ Pu Y : Word}
    (hv : (nodeValue (recordKit X rk) r (r.bigonForm d).node).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hJ : (nodeValue (recordKit X rk) r (r.bigonForm d).map).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hQ : MagicBlocks.OnWord (routeBlocks X).letters (itemsString r.program ((r.bigonPre d).map r.wlpItemPair)))
    (hRY : R₁ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) = Pu ++ Y)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length) (hPu : itemsString r.program (r.leafUPairs d) = Pu)
    (hQu : MagicBlocks.OnWord (routeBlocks X).letters Pu) (n : List ℕ) :
    Backward (r.program ++ (routeLeafEmission X rk).prog r d) ∧
      (∀ x ∈ (routeLeafEmission X rk).exprs r d,
        x.NodesBelow (r.program ++ (routeLeafEmission X rk).prog r d).length) ∧
      (((routeLeafEmission X rk).forms r d).getLastD
        ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r d).length - 1, none, none, 0⟩).node <
        (r.exprs ++ (routeLeafEmission X rk).exprs r d).length ∧
      (r.withEmission (routeLeafEmission X rk) d).FormSoundAt (recordKit X rk) (kit (routeBlocks X))
        (((routeLeafEmission X rk).forms r d).getLastD
          ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r d).length - 1, none, none, 0⟩) ∧
      OptBank (routeBank X) true (((routeLeafEmission X rk).forms r d).getLastD
          ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r d).length - 1, none, none, 0⟩).right ∧
      OptBank (routeBank X) false (((routeLeafEmission X rk).forms r d).getLastD
          ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r d).length - 1, none, none, 0⟩).left ∧
      routeGen X (nodeValue (recordKit X rk) (r.withEmission (routeLeafEmission X rk) d)
        (((routeLeafEmission X rk).forms r d).getLastD
          ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r d).length - 1, none, none, 0⟩).map) ∧
      (((routeLeafEmission X rk).readout r d = none ∧ (routeLeafData X rk r d n).2.2.2.2.2.1 = []) ∨
        ∃ k p, (routeLeafEmission X rk).readout r d = some (k, p) ∧
          (routeLeafData X rk r d n).2.2.2.2.2.1 = [.decoder k n] ∧
          p < (r.program ++ (routeLeafEmission X rk).prog r d).length ∧
          (r.program ++ (routeLeafEmission X rk).prog r d).word p =
            (((routeLeafWire X rk r d).map (recordKit X rk).wire).toList.map fun N => (N.1, !N.2))) ∧
      (nodeValue (recordKit X rk) (r.withEmission (routeLeafEmission X rk) d)
        (((routeLeafEmission X rk).forms r d).getLastD
          ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r d).length - 1, none, none, 0⟩).node).tgt =
        Y ++ (((routeLeafWire X rk r d).map (recordKit X rk).wire).toList.map fun N => (N.1, !N.2)) ++ Pu ∧
      ∀ a b u, Valid (kit (routeBlocks X)).dim Y a →
        Valid (kit (routeBlocks X)).dim
          (((routeLeafWire X rk r d).map (recordKit X rk).wire).toList.map fun N => (N.1, !N.2)) b →
        Valid (kit (routeBlocks X)).dim Pu u →
        (nodeValue (recordKit X rk) (r.withEmission (routeLeafEmission X rk) d)
          (((routeLeafEmission X rk).forms r d).getLastD
            ⟨(r.exprs ++ (routeLeafEmission X rk).exprs r d).length - 1, none, none, 0⟩).node).f (a ++ b ++ u) [] =
          (routeLeafData X rk r d n).2.2.2.1 * (routeLeafData X rk r d n).1 (u ++ a) b := by
  have hMC : MapClosure (recordKit X rk).A.dim (routeBlocks X).letters (routeGen X) := by
    rw [recordKit_dim X rk]; exact routeGen_mapClosure X (routeBlocks X).letters
  have hdim := recordKit_dim X rk
  have hbl : ∀ s b, routeBank X s b → ((recordKit X rk).wire b).1 ∈ (routeBlocks X).letters :=
    fun s b h => routeBank_letters h
  set ops := routeFormOps X rk with hops
  set lk := routeLeafEmission X rk with hlk
  have hlkdef : lk = leafEmission ops vacScalar routeDecoder := rfl
  set f₁ := (r.leafAligned ops d).2 with hf₁
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set J := nodeValue (recordKit X rk) s₁ f₁.map with hJdef
  have hform : (lk.forms r d).getLastD ⟨(r.exprs ++ lk.exprs r d).length - 1, none, none, 0⟩ =
      (r.leafRun ops vacScalar d).2 := rfl
  have hro : lk.readout r d = (f₁.sideWire (r.hubSide d)).map fun m => (routeDecoder (r.hubSide d) m,
      s₁.program.length + 1) := rfl
  have hwire : routeLeafWire X rk r d = f₁.sideWire (r.hubSide d) := rfl
  rw [hform]
  cases hM : f₁.sideWire (r.hubSide d) with
  | none =>
    obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈⟩ := leafRun_none (recordKit_detachedLocal X rk) hdim PL ops hMC hbl vacScalar
      hg hf hR hL hgen hl₁ hv hJ hQ hRY hlU hPu hQu hM
    obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := leafEmission_general ops vacScalar routeDecoder y₁ y₂ y₃ y₄ y₅ y₆
    obtain ⟨hp, he⟩ := leafEmission_with ops vacScalar routeDecoder r d y₆
    rw [leafEmission_form] at g₃ g₄
    have hE : nodeValue (recordKit X rk) (r.withEmission lk d) (r.leafRun ops vacScalar d).2.node =
        nodeValue (recordKit X rk) (r.leafRun ops vacScalar d).1 (r.leafRun ops vacScalar d).2.node :=
      nodeValue_congr_progExprs _ hp he _
    rw [hE, hwire, hM]
    refine ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, .inl ⟨by rw [hro, hM]; rfl, by simp [routeLeafData, hwire, hM]⟩, ?_,
      fun a b u va vb vu => ?_⟩
    · simpa using y₇
    · simp only [Option.map_none, Option.toList_none, List.map_nil] at vb
      obtain rfl : b = [] := by cases vb; rfl
      rw [List.append_nil, y₈ a u (hdim ▸ va) (hdim ▸ vu)]
      have hc : (routeLeafData X rk r d n).2.2.2.1 = 1 := by simp [routeLeafData, hwire, hM]
      rw [hc, one_mul]
      cases hs : r.hubSide d
      · have hl : f₁.left = none := by rw [hs] at hM; exact hM
        obtain ⟨t₁, t₂⟩ := baseOf_tgt_f (K := recordKit X rk) (wire := (recordKit X rk).wire)
          (vac := (routeBanks X).vac) f₁.right none (fun N _ => recordKit_baseIsVac (X := X) (rk := rk) N)
          (fun N h => by cases h)
        simp only [routeLeafData, hs, Bool.false_eq_true, ite_false]
        rw [hl, t₁, hdim]
        simp only [Option.map_none, Option.toList_none, List.append_nil]
        refine sumOver_congr _ _ fun β vβ => ?_
        rw [t₂ _ β (by simpa using vβ)]
        simp only [Option.map_none, Option.toList_none, List.append_nil]
        rfl
      · have hr : f₁.right = none := by rw [hs] at hM; exact hM
        obtain ⟨t₁, t₂⟩ := baseOf_tgt_f (K := recordKit X rk) (wire := (recordKit X rk).wire)
          (vac := (routeBanks X).vac) none f₁.left (fun N h => by cases h)
          (fun N _ => recordKit_baseIsVac (X := X) (rk := rk) N)
        simp only [routeLeafData, hs, ite_true]
        rw [hr, t₁, hdim]
        simp only [Option.map_none, Option.toList_none, List.nil_append]
        refine sumOver_congr _ _ fun β vβ => ?_
        rw [t₂ _ β (by simpa using vβ)]
        simp only [Option.map_none, Option.toList_none, List.nil_append]
        rfl
  | some m =>
    obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, y₁₀, y₁₁⟩ := leafRun_some (recordKit_detachedLocal X rk) hdim PL ops hMC
      hbl vacScalar hg hf hR hL hgen hl₁ hv hJ hQ hRY hlU hPu hQu hM
    obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := leafEmission_general ops vacScalar routeDecoder y₁ y₂ y₃ y₄ y₅ y₆
    obtain ⟨hp, he⟩ := leafEmission_with ops vacScalar routeDecoder r d y₆
    rw [leafEmission_form] at g₃ g₄
    have hE : nodeValue (recordKit X rk) (r.withEmission lk d) (r.leafRun ops vacScalar d).2.node =
        nodeValue (recordKit X rk) (r.leafRun ops vacScalar d).1 (r.leafRun ops vacScalar d).2.node :=
      nodeValue_congr_progExprs _ hp he _
    have hp' : r.program ++ lk.prog r d = (r.leafRun ops vacScalar d).1.program := hp
    rw [hE, hwire, hM]
    refine ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, .inr ⟨routeDecoder (r.hubSide d) m, s₁.program.length + 1,
      by rw [hro, hM]; rfl, by simp [routeLeafData, hwire, hM], by rw [hp']; exact y₉, by rw [hp', y₈]; simp [WordNode.dualWord]⟩,
      by rw [y₁₀]; simp [WordNode.dualWord], fun a b u va vb vu => ?_⟩
    simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil] at vb
    obtain ⟨b0, rfl, hb0⟩ : ∃ b0, b = [b0] ∧ b0 < (kit (routeBlocks X)).dim m := by
      cases vb with
      | cons h hr => cases hr; exact ⟨_, rfl, h⟩
    rw [y₁₁ a b0 u (valid_length va) (valid_length vu) (by rw [hdim]; exact hb0)]
    have hc : (routeLeafData X rk r d n).2.2.2.1 = (recordKit X rk).const (vacScalar m) := by
      simp [routeLeafData, hwire, hM]
    rw [hc]
    congr 1
    have key : ∀ (o : Option ℕ) (g : List ℕ → ℂ),
        sumOver (recordKit X rk).A.dim (optWire (recordKit X rk) o) (fun β => g β * (optBase (recordKit X rk) o).f β []) =
          sumOver (kit (routeBlocks X)).dim (o.map (recordKit X rk).wire).toList
            (fun β => g β * vacProd (routeBanks X).vac (o.map (recordKit X rk).wire).toList β) := by
      intro o g
      obtain ⟨-, t₂⟩ := optBase_spec (K := recordKit X rk) (wire := (recordKit X rk).wire)
        (vac := (routeBanks X).vac) o (fun N _ => recordKit_baseIsVac (X := X) (rk := rk) N)
      rw [hdim, show optWire (recordKit X rk) o = (o.map (recordKit X rk).wire).toList from
        (option_toList_map _ o).symm]
      exact sumOver_congr _ _ fun β vβ => by rw [show optBase (recordKit X rk) o = (o.map (recordKit X rk).base).getD NVal.unit from rfl, t₂ _ β vβ]
    cases hs : r.hubSide d
    · simp only [BVForm.sideWire, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, routeLeafData, hs]
      exact key f₁.right _
    · simp only [BVForm.sideWire, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, routeLeafData, hs]
      exact key f₁.left _

end Route

end SymPlGH.Paper.Section14Record
