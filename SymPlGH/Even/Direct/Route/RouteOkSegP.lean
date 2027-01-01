module

public import SymPlGH.Evaluation.Odd.Record.Row.RowOkSegmentP
public import SymPlGH.Even.Direct.Route.RouteLeafTablesT

/-!
# The segment of the ok fibres of the transports as a program, at the route

Lemma 14.36 (the test of the read table is free of the tuple), Lemma 14.38 (the
programs of the record), with the quotient lemma (Lemma 12.4).

The keys of a transport token are the pairs of a column and a slot, the key `col dS + a` the pair `(col, a)`
(`okKeysCA`, `getElem_okKeysCA`). The values of a key at a token are, for every value `b` of the direction other than
the last, the code of `b` when the test of the read table at the frame of the token passes, and the code of the last
value otherwise (`okSegValsProgram`, `okSegValsProgram_run`); the segment of the ok fibres is the program of the fibres of labels
on these items over the transport tokens (`okSegProgram`, `okSegProgram_run`). It has the facts of the fold (`preFacts_okSegP`),
and the fibre of a value at a key of a transport token is the part of the domain where the direction of the column
takes the value and the value passes the test (`foldRel_okSegP_tok`). At the route, the fibres of the directions passing
the test at the table entries of the walk are these fibres (`routeOkSeg_hFO`, the hypothesis `hFO` of
`routeLeaves_tableT` at the indices `okSegIdxTok`), and they lie in the definitions (`routeOkSeg_hFOLt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.SeedKit (mapWith mapWith_run)

section Keys

/-- **The keys of a transport token**: the pairs of a column below `nb` and a slot below `dS`, column by column. -/
abbrev okKeysCA (nb dS : ℕ) : List (ℕ × ℕ) := okSegKeys (List.range nb) (List.range dS)

/-- There are `nb * dS` ok keys. -/
theorem length_okKeysCA (nb dS : ℕ) : (okKeysCA nb dS).length = nb * dS := by
  rw [length_okSegKeys, List.length_range, List.length_range]

/-- A pair is an ok key exactly when both components are in range. -/
theorem mem_okKeysCA {nb dS : ℕ} {k : ℕ × ℕ} : k ∈ okKeysCA nb dS ↔ k.1 < nb ∧ k.2 < dS := by
  constructor
  · intro h
    obtain ⟨t, ht, hk⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact ⟨List.mem_range.mp ht, List.mem_range.mp ha⟩
  · rintro ⟨h1, h2⟩
    exact List.mem_flatMap.mpr ⟨k.1, List.mem_range.mpr h1, List.mem_map.mpr ⟨k.2, List.mem_range.mpr h2, rfl⟩⟩

/-- The flattened index of an ok key is below `nb * dS`. -/
theorem okKeysCA_bound {nb dS col a : ℕ} (hc : col < nb) (ha : a < dS) : col * dS + a < nb * dS := by
  have := okSeg_bound (List.range nb) (List.range dS) (m := col) (i := a) (by simpa using hc) (by simpa using ha)
  simpa using this

/-- **The key `col dS + a` is the pair of the column and the slot.** -/
theorem getElem_okKeysCA {nb dS col a : ℕ} (hc : col < nb) (ha : a < dS) (h : col * dS + a < (okKeysCA nb dS).length) :
    (okKeysCA nb dS)[col * dS + a] = (col, a) := by
  have hc' : col < (List.range nb).length := by simpa using hc
  have ha' : a < (List.range dS).length := by simpa using ha
  have e := getElem?_okSegKeys (List.range nb) (List.range dS) hc' ha'
  simp only [List.length_range, List.getElem_range] at e
  rw [List.getElem?_eq_getElem h] at e
  exact Option.some.inj e

end Keys

section Programs

variable {E H : Type} {eE : BitEncoding E} (eH : BitEncoding H) {r nP : ℕ} (enc : Fin (nP + 1) → Fin r)

/-- The encoding of the frame of a token: the token, the offset, the right lift and the input. -/
abbrev tokFrameBits : BitEncoding (ℕ × ℕ × H × H) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding eH eH))

/-- The encoding of the input of the test of the read table: the frame of a token, a column, a slot and a value. -/
abbrev okvInBits (eE : BitEncoding E) : BitEncoding (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) :=
  prodBitEncoding eE (prodBitEncoding (tokFrameBits eH) (prodBitEncoding NB (prodBitEncoding NB NB)))

/-- The test of the read table at a token, a key and a value, read at the frame of the token. -/
def okvAt (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH))
    (okvProgram : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eE) BB) (e : E) (t : ℕ) (k : ℕ × ℕ)
    (b : Fin nP) : Bool :=
  okvProgram.run (e, (frP.run (e, t), (k.1, k.2, b.val)))

/-- The code of a value of the direction other than the last, as a fixed table. -/
def encSP : Program (Fin nP) (Fin r) (finBitEncoding nP) (finBitEncoding r) :=
  fixedFiniteValueTableProgram (finBitEncoding nP) (finBitEncoding r) (List.finRange nP) (fun b => enc b.castSucc)
    (enc (Fin.last nP))

/-- Running the program `encSP enc` on `b` returns `enc b.castSucc`. -/
theorem encSP_run (b : Fin nP) : (encSP enc).run b = enc b.castSucc :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ b (List.mem_finRange b)

/-- The number of a value, as a fixed table. -/
def finValP (nP : ℕ) : Program (Fin nP) ℕ (finBitEncoding nP) NB :=
  fixedFiniteValueTableProgram (finBitEncoding nP) NB (List.finRange nP) Fin.val 0

/-- Running the program `finValP nP` on `b` returns `b.val`. -/
theorem finValP_run (b : Fin nP) : (finValP nP).run b = b.val :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ b (List.mem_finRange b)

/-- **The values of a key at a token as a program**: for every value other than the last, its code when the test of
the read table at the frame of the token passes, the code of the last value otherwise. -/
def okSegValsProgram (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH))
    (okvProgram : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eE) BB) :
    Program (E × (ℕ × (ℕ × ℕ))) (List (Fin r)) (keyInBits eE) (listBitEncoding (finBitEncoding r)) :=
  let eP : Program (Fin nP × (E × (ℕ × (ℕ × ℕ)))) E (prodBitEncoding (finBitEncoding nP) (keyInBits eE)) eE :=
    (projectFirst _ _).comp (projectSecond _ _)
  let tP : Program (Fin nP × (E × (ℕ × (ℕ × ℕ)))) ℕ (prodBitEncoding (finBitEncoding nP) (keyInBits eE)) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let kP : Program (Fin nP × (E × (ℕ × (ℕ × ℕ)))) (ℕ × ℕ) (prodBitEncoding (finBitEncoding nP) (keyInBits eE))
      (prodBitEncoding NB NB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let okProgram : Program (Fin nP × (E × (ℕ × (ℕ × ℕ)))) Bool (prodBitEncoding (finBitEncoding nP) (keyInBits eE)) BB :=
    okvProgram.comp (eP.fanout ((frP.comp (eP.fanout tP)).fanout (((projectFirst _ _).comp kP).fanout
      (((projectSecond _ _).comp kP).fanout ((finValP nP).comp (projectFirst _ _))))))
  (mapWith (ifProgram okProgram ((encSP enc).comp (projectFirst _ _)) (constant _ (finBitEncoding r) (enc (Fin.last nP))))).comp
    ((constant _ (listBitEncoding (finBitEncoding nP)) (List.finRange nP)).fanout (Program.identity _))

/-- Running the ok segment values program returns the ok values of the transports. -/
theorem okSegValsProgram_run (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH))
    (okvProgram : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eE) BB) (e : E) (t : ℕ) (k : ℕ × ℕ) :
    (okSegValsProgram eH enc frP okvProgram).run (e, (t, k)) =
      (List.finRange nP).map fun b => if okvAt eH frP okvProgram e t k b then enc b.castSucc else enc (Fin.last nP) := by
  simp only [okSegValsProgram, Program.comp_run, Program.fanout_run, mapWith_run, ifProgram_run, constant_run,
    Program.identity_run, projectFirst_run, projectSecond_run, encSP_run, finValP_run, okvAt]
  rfl

/-- **The segment of the ok fibres as a program**: the fibres of labels on the items of the segment over the transport
tokens (the tokens of tag `2`), at the keys of the columns and slots, with the supports `jBP`, the labels `ℓP` and the
values `okSegValsProgram`. -/
def okSegProgram {A' : Type} {eA' : BitEncoding A'} (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (nb dS : ℕ)
    (jBP ℓP : Program (E × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eE) NB)
    (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH))
    (okvProgram : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eE) BB) :
    Program E (FoldDefs r) eE (SymPlGH.Evaluation.Summation.foldDefsBits r) :=
  labelFibreDefsProgram (okSegItemsProgram (trToksProgram toksP tagP) (okKeysCA nb dS) jBP ℓP (okSegValsProgram eH enc frP okvProgram))

variable {A' : Type} {eA' : BitEncoding A'} (toksP : Program E (List A') eE (listBitEncoding eA'))
  (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (nb dS : ℕ)
  (jBP ℓP : Program (E × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eE) NB)
  (frP : Program (E × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eE NB) (tokFrameBits eH))
  (okvProgram : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eE) BB)

/-- **The program of the segment runs the fibres of labels on the items of the ok fibres** at the transport tokens. -/
theorem okSegProgram_run (e : E) :
    (okSegProgram eH enc toksP tagP nb dS jBP ℓP frP okvProgram).run e =
      labelFibreDefs (okSegItems ((trToksProgram toksP tagP).run e) (okKeysCA nb dS) (fun t k => jBP.run (e, (t, k)))
        (fun t k => ℓP.run (e, (t, k))) nP enc (okvAt eH frP okvProgram e)) := by
  rw [okSegProgram, labelFibreDefsProgram_run, okSegItemsProgram_run nP enc (trToksProgram toksP tagP) (okKeysCA nb dS) jBP ℓP
    (okSegValsProgram eH enc frP okvProgram) (fun e t k b => okvAt eH frP okvProgram e t k b)
    (fun e t k => okSegValsProgram_run eH enc frP okvProgram e t k)]

/-- The segment has as many definitions as the transport tokens times the keys times the values other than the last. -/
theorem length_okSegP (e : E) :
    ((okSegProgram eH enc toksP tagP nb dS jBP ℓP frP okvProgram).run e).length =
      ((trToksProgram toksP tagP).run e).length * (nb * dS) * nP := by
  rw [okSegProgram_run, length_okFibres, length_okSegKeys, length_okKeysCA]

/-- **The index of the ok fibre of a value at a column and a slot of a token**: at a transport token, the fibre after
the base `b₀` at the position of the token among the transport tokens; at the other tokens, the first definition. -/
def okSegIdxTok (e : E) (b₀ tok col a b : ℕ) : ℕ :=
  if tok ∈ (trToksProgram toksP tagP).run e then
    b₀ + ((trIdxProgram toksP tagP).run (e, tok) * (nb * dS) + (col * dS + a)) * nP + b
  else 0

/-- **The ok fibres lie in the definitions** when the segment follows the base `b₀` inside them and there is a first
definition. -/
theorem okSegIdxTok_lt (e : E) (b₀ L : ℕ) (hL : b₀ + ((trToksProgram toksP tagP).run e).length * (nb * dS) * nP ≤ L)
    (hpos : 0 < L) (tok : ℕ) {col a b : ℕ} (hc : col < nb) (ha : a < dS) (hb : b < nP) :
    okSegIdxTok (nP := nP) toksP tagP nb dS e b₀ tok col a b < L := by
  unfold okSegIdxTok
  split_ifs with ht
  · obtain ⟨hm, -⟩ := trToks_getElem_trIdx toksP tagP e ht
    have h1 : (trIdxProgram toksP tagP).run (e, tok) * (nb * dS) + (col * dS + a) <
        ((trToksProgram toksP tagP).run e).length * (nb * dS) :=
      calc _ < (trIdxProgram toksP tagP).run (e, tok) * (nb * dS) + nb * dS :=
            Nat.add_lt_add_left (okKeysCA_bound hc ha) _
        _ = ((trIdxProgram toksP tagP).run (e, tok) + 1) * (nb * dS) := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hm
    have h2 : ((trIdxProgram toksP tagP).run (e, tok) * (nb * dS) + (col * dS + a)) * nP + b <
        ((trToksProgram toksP tagP).run e).length * (nb * dS) * nP :=
      calc _ < ((trIdxProgram toksP tagP).run (e, tok) * (nb * dS) + (col * dS + a)) * nP + nP := Nat.add_lt_add_left hb _
        _ = ((trIdxProgram toksP tagP).run (e, tok) * (nb * dS) + (col * dS + a) + 1) * nP := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    omega
  · exact hpos

variable {n q : ℕ} (op : Fin q → Fin q → Fin q → Fin q) (dom : (Fin n → Fin q) → Prop)
  (lab : ℕ → (Fin n → Fin q) → Fin r) (dir : ℕ → ℕ → (Fin n → Fin q) → Fin (nP + 1))

/-- **The segment of the ok fibres has the facts of the fold** (Section 12) when at every transport token, column and
slot the support lies before the segment, the label is the direction of the column read through the injective code
on the support, the support is the part of the domain where the direction is not the last value, and the support is
preserved with the direction a congruence of it. -/
theorem preFacts_okSegP (e : E) (pre : FoldDefs r) (b : ℕ)
    (hb : ∀ t ∈ (trToksProgram toksP tagP).run e, ∀ col < nb, ∀ a < dS, jBP.run (e, (t, (col, a))) < b)
    (henc : Function.Injective enc)
    (hlab : ∀ t ∈ (trToksProgram toksP tagP).run e, ∀ col < nb, ∀ a < dS, ∀ z, dom z → dir t col z ≠ Fin.last _ →
      lab (ℓP.run (e, (t, (col, a)))) z = enc (dir t col z))
    (hsupp : ∀ t ∈ (trToksProgram toksP tagP).run e, ∀ col < nb, ∀ a < dS, ∀ z,
      FoldRel dom (fun _ _ => False) lab pre (jBP.run (e, (t, (col, a)))) z ↔ dom z ∧ dir t col z ≠ Fin.last _)
    (hpres : ∀ t ∈ (trToksProgram toksP tagP).run e, ∀ col < nb,
      PreservesRelation op (fun z => dom z ∧ dir t col z ≠ Fin.last _))
    (hcong : ∀ t ∈ (trToksProgram toksP tagP).run e, ∀ col < nb,
      LabelCongruence op (fun z => dom z ∧ dir t col z ≠ Fin.last _) (dir t col)) :
    PreFacts op dom lab pre b ((okSegProgram eH enc toksP tagP nb dS jBP ℓP frP okvProgram).run e) := by
  rw [okSegProgram_run]
  exact preFacts_okSeg _ _ _ _ nP enc _ op dom lab (fun t k => dir t k.1) pre b
    (fun t ht k hk => hb t ht k.1 (mem_okKeysCA.mp hk).1 k.2 (mem_okKeysCA.mp hk).2) henc
    (fun t ht k hk => hlab t ht k.1 (mem_okKeysCA.mp hk).1 k.2 (mem_okKeysCA.mp hk).2)
    (fun t ht k hk => hsupp t ht k.1 (mem_okKeysCA.mp hk).1 k.2 (mem_okKeysCA.mp hk).2)
    (fun t ht k hk => hpres t ht k.1 (mem_okKeysCA.mp hk).1)
    (fun t ht k hk => hcong t ht k.1 (mem_okKeysCA.mp hk).1)

variable (base : ℕ → (Fin n → Fin q) → Prop)

/-- **The relation of the ok fibre of a value at a column and a slot of a transport token**: the part of the domain
where the direction of the column at the token takes the value and the value passes the test of the read table at the
frame of the token. -/
theorem foldRel_okSegP_tok (e : E) (pre₀ rest : FoldDefs r) {t col a : ℕ}
    (ht : t ∈ (trToksProgram toksP tagP).run e) (hc : col < nb) (ha : a < dS) (v : Fin nP)
    (hb : jBP.run (e, (t, (col, a))) < pre₀.length) (henc : Function.Injective enc)
    (hlab : ∀ z, dom z → dir t col z ≠ Fin.last _ → lab (ℓP.run (e, (t, (col, a)))) z = enc (dir t col z))
    (hsupp : ∀ z, FoldRel dom base lab (pre₀ ++ ((okSegProgram eH enc toksP tagP nb dS jBP ℓP frP okvProgram).run e ++ rest))
      (jBP.run (e, (t, (col, a)))) z ↔ dom z ∧ dir t col z ≠ Fin.last _) (z : Fin n → Fin q) :
    FoldRel dom base lab (pre₀ ++ ((okSegProgram eH enc toksP tagP nb dS jBP ℓP frP okvProgram).run e ++ rest))
        (pre₀.length + ((trIdxProgram toksP tagP).run (e, t) * (nb * dS) + (col * dS + a)) * nP + v) z ↔
      dom z ∧ dir t col z = v.castSucc ∧ okvAt eH frP okvProgram e t (col, a) v = true := by
  have hi : col * dS + a < (okKeysCA nb dS).length := by
    rw [length_okKeysCA]
    exact okKeysCA_bound hc ha
  have hk := getElem_okKeysCA hc ha hi
  rw [okSegProgram_run] at hsupp ⊢
  have e' := foldRel_okSeg_tok (okKeysCA nb dS) (fun t k => jBP.run (e, (t, k))) (fun t k => ℓP.run (e, (t, k))) nP
    enc (okvAt eH frP okvProgram e) dom lab (fun t k => dir t k.1) base toksP tagP e pre₀ rest ht hi v
    (by rw [hk]; exact hb) henc (by rw [hk]; exact hlab) (by rw [hk]; exact hsupp) z
  rw [hk, length_okKeysCA] at e'
  exact e'

end Programs

end SymPlGH.Evaluation.Odd.Record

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
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL M τ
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
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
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
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd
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

end OkSegment

end Words

end SymPlGH.Record.Direct
