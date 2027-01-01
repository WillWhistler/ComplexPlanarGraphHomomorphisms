module

public import SymPlGH.Paper.Section14Rule1Lemma
public import SymPlGH.Paper.Section14Rule3Lemma
public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Even.Direct.Route.RouteDualLines
public import SymPlGH.Paper.Section14CompositeDiscs
public import SymPlGH.Paper.Section14Rule3BentMap

/-!
# Lemmas 14.50 and 14.52 (Rules 1 and 3) at the expansion `D⁺`

The rules of Section 14.10 compute the value of a disc of the family of `D⁺` from the values of the discs inside it.
Here they are read at the typed datum of the expansion (`plusTDatum`): its lines (`plusML`), the twists of its lifts
(`plusTwist`, `plusAct`), the lifted letters of its untyped datum, its coupon matrices with mirrors and its genuine cups
and caps (`plusLoopCaps`). The lift group is finite, the twists satisfy the twist laws and twist the typed letters, the
duals of the typed letters are the lifted duals, the lines have the rows of the turns and the transposed lines of the
duals, and every line letter meets every block. So the rules hold there with the hypotheses of the print only: the
letters of the front of a disc are auxiliary wires, read as lines at every lift (the front of a disc meets auxiliary
wires only, and its space is that of its pure numbered string).

* `lemma_14_50_printed`: **Lemma 14.50 (Rule 1)** at `D⁺`;
* `lemma_14_52_printed`: **Lemma 14.52 (Rule 3)** at `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon signature of the expansion with mirrors. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The typed letters of the expansion are twisted by the copy reorders.** -/
theorem plus_twistsLettersU : TwistsLetters (plusTwist X R ex) (𝐓𝐋𝐔) (plusTD_laws X R ex) :=
  plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)

/-- **Lemma 14.50 (Rule 1: a local tensor) at the expansion `D⁺`.** Let the disc `Δ` of the family of `D⁺` be
obtained by (C1) from the local tensor `Λ'` in its port and the discs of the arrangement `F`, its front `v` a string of
numbered letters (auxiliary wires, read as lines at every lift). Then the value of `Δ` at every station is
`Λ_𝐥(val_{Δ₁}, …, val_{Δₘ})` at the stations of the smaller discs, `Λ_𝐥` is zero where the lists or the summands do not
agree at a place where two maps are composed, and the maps `Λ_𝐥` come from a finite list (`Rule1Clauses`). -/
theorem lemma_14_50_printed_core {u w v : List (Fin (plusRD X R ex).letters)} (Λ' : Expr (𝐒) u w) (F : C1Front (𝐒) w v)
    (hfront : ∀ a ∈ v, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) :
    Rule1Clauses (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) Λ' F :=
  lemma_14_50 (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) Λ' F hfront

/-- **The legs of a (C1) construction carry no numbers of their own** (Section 14.10, (C1): "the identity is understood
on the legs of `Λ` that lie in the front"): in the family of discs the term of a leg of a construction (C1) is the
identity on its string, and the labels of an identity are a list alone, with no reader slot. So the number of a letter
of a leg in the front is its front number only, and no two numbers meet there. -/
theorem c1_legs_identity {W' A' : Type} (Kd : SymPlGH.Paper.Section14Composite.Kinds W' A') (w : List W')
    (r : SymPlGH.Paper.Section14Composite.Body W' A') {n : ℕ} {S : CouponSignature n} {G : Type}
    (readers : Fin n → ℕ) (u : List (Fin n)) :
    SymPlGH.Paper.Section14Composite.Body.term Kd (.leg w r) =
        .tensor (.ident w) (SymPlGH.Paper.Section14Composite.Body.term Kd r) ∧
      Expr.Labels G readers (Expr.id (S := S) u) = G :=
  ⟨rfl, rfl⟩

/-- **The dual of a lifted letter of the expansion is the lifted dual letter at the lift after it.** -/
theorem plus_hdual (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (plusRD X R ex).letters) :
    (𝐓𝐋𝐔).lo ((𝐓𝐋𝐔).σ a * l) ((plusLoopCaps X R ex).dual a) = (plusTDatum X R ex).dual ((𝐓𝐋𝐔).lo l a) :=
  (routeLifted_dual (C := plusTD X R ex) (f := 𝐟) (conj := 𝐜) (routePerm X)
    (tablePerm_dual D DL DR C X.fixed X.finite) l a).symm

/-- **A letter of the expansion and its dual have one number of readers.** -/
theorem plus_readers_dual (a : Fin (plusRD X R ex).letters) :
    (plusRD X R ex).readerCount ((plusLoopCaps X R ex).dual a) = (plusRD X R ex).readerCount a :=
  calc (plusRD X R ex).readerCount ((plusLoopCaps X R ex).dual a)
      = (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo ((𝐓𝐋𝐔).σ a * 1) ((plusLoopCaps X R ex).dual a)) := ((𝐡𝐫) _ _).symm
    _ = (plusTDatum X R ex).readerCount ((plusTDatum X R ex).dual ((𝐓𝐋𝐔).lo 1 a)) := by rw [plus_hdual]
    _ = (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo 1 a) :=
      congrArg (plusTDatum X R ex).slots ((plusTD X R ex).letterSort_dual _).symm
    _ = (plusRD X R ex).readerCount a := (𝐡𝐫) 1 a

/-- **The nonvanishing clauses of Lemma 14.52 at every station**, at the numbers that the runs give the fronts: the
two legs of every letter lie on one run and carry its number (`bendNums`). The disc of a bend has `κ ≠ 0`, a pairing
has `κ' ≠ 0`, and a wire of the port bent into the front has `κ' ≠ 0`, at every right offset and every station. -/
abbrev Rule3Run : Prop :=
  (∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (tU : TSel (𝐫𝐝)),
    (∀ a ∈ bendWord (plusLoopCaps X R ex) (TSel.letters tU), ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) →
    ∀ c, cupConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) ρ (TSel.letters tU)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bendNums (plusLoopCaps X R ex) (plus_readers_dual X R ex) tU)
        (leftLift (𝐓𝐋𝐔).σ (bendWord (plusLoopCaps X R ex) (TSel.letters tU)) ρ)) c ≠ 0) ∧
  (∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (tU : TSel (𝐫𝐝)),
    (∀ a ∈ bendWord (plusLoopCaps X R ex) (TSel.letters tU), ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) →
    ∀ c, capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) ρ (TSel.letters tU)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bendNums (plusLoopCaps X R ex) (plus_readers_dual X R ex) tU)
        (leftLift (𝐓𝐋𝐔).σ (bendWord (plusLoopCaps X R ex) (TSel.letters tU)) ρ)) c ≠ 0) ∧
  (∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (plusRD X R ex).letters) (i : Fin ((𝐫𝐝) a)),
    (∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) →
    (∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l ((plusLoopCaps X R ex).dual a))) →
    ∀ c, letterCupConst (plusMLs X R ex)
      ((𝐓𝐋𝐔).word [(plusLoopCaps X R ex).dual a, a] (leftLift (𝐓𝐋𝐔).σ [(plusLoopCaps X R ex).dual a, a] ρ))
      [slotAt (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [(plusLoopCaps X R ex).dual a] (leftLift (𝐓𝐋𝐔).σ [a] ρ))
          ((plusLoopCaps X R ex).dual a) (Fin.cast (plus_readers_dual X R ex a).symm i),
        slotAt (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] ρ) a i] c ≠ 0)

/-- **A wire of the port bent into the front, at the map of Rule 3** (Lemma 14.52), at the numbers that the runs give
the two legs: at every right offset and every station `c`, with `c''` the image of `c` under the matching of the bent
letter, `val_Δ(z, c) = κ' · J(val_Δ'(z, c''))`, the map `J : v' ↦ v' ∘ (1 ⊗ u)` of the unit vector of the bent wire
(`bentMap`) is bijective on the space of the value of `Δ'` (`bentSpace`), and `val_Δ(z, c) ≠ 0 ⟺ J(val_Δ'(z, c'')) ≠ 0`
(`Rule3BentAt`, with `κ' ≠ 0`). -/
abbrev Rule3BentRun : Prop :=
  ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {p v' : List (Fin (plusRD X R ex).letters)}
    (a : Fin (plusRD X R ex).letters) (D' : Expr (𝐒) (p ++ [(plusLoopCaps X R ex).dual a]) v')
    (μ' : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) D') (tw' : TSel (𝐫𝐝)) (htw' : TSel.letters tw' = v')
    (i : Fin ((𝐫𝐝) a)),
    (∀ x ∈ v' ++ [a], ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l x)) →
    (∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l ((plusLoopCaps X R ex).dual a))) →
    ∀ (c c'' : Fin (plusML X R ex).blocks),
    (plusML X R ex).leftOf [slotAt (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] ρ) a i] c = some c'' →
    ∀ (ht' : (plusML X R ex).leftOf [slotAt (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ [(plusLoopCaps X R ex).dual a] (leftLift (𝐓𝐋𝐔).σ [a] ρ)) ((plusLoopCaps X R ex).dual a)
        (Fin.cast (plus_readers_dual X R ex a).symm i)] c'' = some c),
    Rule3BentAt (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (act := plusAct X R ex) ρ a D' μ' tw' htw' i
        (Fin.cast (plus_readers_dual X R ex a).symm i) c c'' ht' ∧
      (bentOut (T := 𝐓𝐋𝐔) (hsize := plusML_size_pos X R ex) ρ p c
          (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            (bendFrontE (plusLoopCaps X R ex) a D')
            (bendFrontLabels (plusLoopCaps X R ex) (plusAct X R ex) ρ a D' μ'
              (Fin.cast (plus_readers_dual X R ex a).symm i) i)
            (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c) ≠ 0 ↔
        bentMap (plusLoopCaps X R ex) (𝐡𝐫) (hsize := plusML_size_pos X R ex) ρ p a
            (Fin.cast (plus_readers_dual X R ex a).symm i) c c'' ht'
          (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] ρ) D' μ'
            tw' htw' c'') ≠ 0)

/-- **Lemma 14.52 (Rule 3: bends) at the expansion `D⁺`.** At the labels that the tuple gives the new nodes and at the
numbers of the fronts (strings of numbered letters): the disc of a bend has at every station a value `κ`; a pairing of
two adjacent parts `Y Y^∨` of the front, and a wire of the port bent into the front, multiply the value of the smaller
disc by `κ'`, at the station or at its image under the matching of the bent letter; the scalars are products of
constants from a finite list, one for each letter (`Rule3Clauses`). At the numbers that the runs give the fronts, `κ`
and `κ'` are nonzero at every station (`Rule3Run`). For a wire of the port the value of `Δ'` stands in the equation
for its image under the map `ρ ↦ (ρ ⊗ 1) ∘ (1 ⊗ unit vector)`, bijective from its space to that of the value of `Δ`,
and the two values vanish together (`Rule3BentRun`). -/
theorem lemma_14_52_printed :
    Rule3Clauses (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (plusAct X R ex) ∧ Rule3Run X R ex ∧
      Rule3BentRun X R ex := by
  suffices h : Rule3Clauses (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (plusAct X R ex) ∧ Rule3Run X R ex by
    refine ⟨h.1, h.2, fun ρ p v' a D' μ' tw' htw' i hfront hdl c c'' hc'' ht' => ?_⟩
    have hB := rule3BentAt_of (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) h.1 ρ a D' μ' tw' htw' i
      (Fin.cast (plus_readers_dual X R ex a).symm i) hfront hdl c c'' hc'' ht'
    exact ⟨hB, hB.2.2 (h.2.2.2 ρ a i (hfront a (List.mem_append_right _ (List.mem_singleton_self a))) hdl c)⟩
  have hCV : ∀ Y, (plusML X R ex).CupVecRows [Y] := fun Y => routeCupVecRows_words (plusTD X R ex)
    (plusTD_rangeSection X R ex) (routeLetters X).conj_emb (plusTD_laws X R ex) (plusWL X R ex)
    (plusTD_readerCount_posT X R ex) (plusML_row X R ex) [Y]
  have hCapV : ∀ Y, (plusWL X R ex).CapVecRows [Y] := fun Y => routeCapVecRows_words (plusTD X R ex)
    (plusTD_rangeSection X R ex) (routeLetters X).conj_emb (plusTD_laws X R ex) (plusWL X R ex)
    (plusTD_readerCount_posT X R ex) (plusML_row X R ex) [Y]
  have hDL : (plusML X R ex).DualLines := routeDualLines (plusTD X R ex) (plusTD_rangeSection X R ex)
    (routeLetters X).conj_emb (plusTD_laws X R ex) (plusWL X R ex) (plusTD_readerCount_posT X R ex)
    (plusML_row X R ex)
  refine ⟨lemma_14_52 (act := plusAct X R ex) (plusMLs X R ex) (plusWL X R ex) (plusLoopCaps X R ex) (𝐡𝐫)
    (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) (plus_hdual X R ex) hCV hCapV hDL
    (fun a => EvenDatumCore.dualAt_dualAt a) (plusML_row X R ex),
    fun ρ tU hf c => cupConst_ne_zero_run (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (plusTwist_lawsAct X R ex)
      (plus_twistsLettersU X R ex) (plus_hdual X R ex) hDL (fun a => EvenDatumCore.dualAt_dualAt a)
      (plusML_row X R ex) (plus_readers_dual X R ex) hCV ρ tU hf c,
    fun ρ tU hf c => capConst_ne_zero_run (plusMLs X R ex) (plusWL X R ex) (plusLoopCaps X R ex) (𝐡𝐫)
      (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) (plus_hdual X R ex) hDL
      (fun a => EvenDatumCore.dualAt_dualAt a) (plusML_row X R ex) (plus_readers_dual X R ex) hCapV ρ tU hf c,
    fun ρ a i hla hld c => bentConst_ne_zero_run (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫)
      (plusTwist_lawsAct X R ex) (plus_hdual X R ex) hDL (fun a => EvenDatumCore.dualAt_dualAt a)
      (plusML_row X R ex) (plus_readers_dual X R ex) hCV ρ a i hla hld c⟩

end SymPlGH.Paper.Section14Record
