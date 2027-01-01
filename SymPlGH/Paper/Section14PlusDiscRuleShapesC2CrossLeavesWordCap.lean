module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesCapInv
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2

/-!
# The read cups and read caps of the letters of an even datum at their words (Lemma 14.51)

The typed read cup of a letter is the read cup of the word of one typed letter, `readCup lo (letterCupOf lo hd) [t]`:
the genuine cup of the letter beside identities, followed by the readers of its two legs; likewise the typed read cap.
At a consistent label the genuine cup of the word of one letter has the value of the genuine cup of the letter beside
the regular coordinates (`unitOf_wordCup_single_heq`), and so has the genuine cap (`unitOf_wordCap_single_heq`). So the
read cup of a letter is killed by the readers of its output at two different slots (`readCup_single_kill`,
`killProp_readCup_single`) and the readers of the letter and its dual at one slot agree on it
(`outEqProp_readCup_single`); the read cap is killed by the readers of its input at two different slots
(`readCap_single_kill`), the readers of the dual letter and the letter at one slot agree before it
(`inEqProp_readCap_single`), and it has a right inverse at labels reading a slot of the dual letter meeting every block
on the left (`exists_readCap_single_rightInv`). No hypothesis on the kind of the letter is used: these hold for colour
letters as well as for numbered letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The genuine cap of a word of one letter is the genuine cap of the letter beside identities, then the empty
identity. -/
theorem sigma_wordCap_single (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (y : Letter) :
    (⟨(WordNode.dualWord [y] ++ [y]).map lo, [], wordCap lo (letterCapOf lo hd) [y]⟩ :
        Σ u v, OExpr R.signature u v) =
      ⟨(([] : List (Fin R.letters)) ++ [lo (dualLetter y), lo y]) ++ [], [],
        Expr.comp (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) []) (letterCapOf lo hd y)) (Expr.id []))
          (Expr.id (S := R.signature) [])⟩ := by
  rw [wordCap.eq_2]
  exact sigma_castSource _ _

/-- The identities beside a map with the empty output on both sides keep its value. -/
theorem firstOnR_passOnR_nil {a b : Fin R.letters} (laws : R.Laws)
    (U : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [a, b]) L.K) :
    (firstOnR ((passOnR (wordPassage (R.refPassage laws) []) U).submatrix (catEquiv [] [])
        (catEquiv [] [a, b])) (WordIdx R.letterDim [])).submatrix (catEquiv ([] ++ []) [])
        (catEquiv ([] ++ [a, b]) []) = U := by
  ext ⟨r, ⟨⟩⟩ ⟨r', q₁, q₂, ⟨⟩⟩
  simp [firstOnR, passOnR, passFirstInv, onSecond, passFirst, RefPassage.trivial, wordPassage, catEquiv,
    appendEquiv, Matrix.mul_apply, Fintype.sum_prod_type]

end Generic

section Datum

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

set_option quotPrecheck false

/-- The genuine cup of a letter of the datum at its datum letter. -/
local notation "𝐜𝐮𝐩" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))
/-- The genuine cap of a letter of the datum at its datum letter. -/
local notation "𝐜𝐚𝐩" => letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))
/-- The read cup of a letter of the datum with its words: `readCup lo (letterCupOf lo hd) [t]` unfolded. -/
local notation "𝐑𝐂" t:max => Expr.comp (wordCup C.lo 𝐜𝐮𝐩 [t])
  (readsOn (S := (C.datum f conj).signature) [C.lo t, C.lo (dualLetter t)])
/-- The read cap of a letter of the datum with its words: `readCap lo (letterCapOf lo hd) [t]` unfolded. -/
local notation "𝐑𝐊" t:max => Expr.comp (readsOn (S := (C.datum f conj).signature) [C.lo (dualLetter t), C.lo t])
  (wordCap C.lo 𝐜𝐚𝐩 [t])

/-- **The value at the unit of the genuine cup of the word of one letter** at a consistent label: the genuine cup of
its datum letter beside the regular coordinates. -/
theorem unitOf_wordCup_single_heq (laws : (C.datum f conj).Laws) (t : Letter)
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount (wordCup C.lo 𝐜𝐮𝐩 [t]))
    (hcn : (C.datum f conj).ConsistentNode laws (wordCup C.lo 𝐜𝐮𝐩 [t]) ℓ) :
    HEq ((C.datum f conj).unitOf laws (wordCup C.lo 𝐜𝐮𝐩 [t]) ℓ)
      ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C.datum f conj) (C.lo t)) := by
  let M := (1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C.datum f conj) (C.lo t)
  let Φ : ∀ u v : List (Fin (C.datum f conj).letters), OExpr (C.datum f conj).signature u v → Prop :=
    fun _ _ E => ∀ ℓ', (C.datum f conj).ConsistentNode laws E ℓ' → HEq ((C.datum f conj).unitOf laws E ℓ') M
  refine transfer_sigma Φ (sigma_wordCup_single C.lo (C.lo_dual_datum (f := f) (conj := conj)) t).symm ?_ ℓ hcn
  intro ℓ' hc'
  rw [(C.datum f conj).unitOf_comp laws _ _ ℓ' hc', unitOf_idTriple laws _ _ ℓ'.2.2 hc'.2.1, Matrix.one_mul]
  exact unitOf_castCup laws (C.lo t) _ _ ℓ'.2.1 hc'.1

/-- **The value at the unit of the genuine cap of the word of one letter** at a consistent label: the genuine cap of
its datum letter beside the regular coordinates. -/
theorem unitOf_wordCap_single_heq (laws : (C.datum f conj).Laws) (t : Letter)
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount (wordCap C.lo 𝐜𝐚𝐩 [t]))
    (hcn : (C.datum f conj).ConsistentNode laws (wordCap C.lo 𝐜𝐚𝐩 [t]) ℓ) :
    HEq ((C.datum f conj).unitOf laws (wordCap C.lo 𝐜𝐚𝐩 [t]) ℓ)
      ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCapMat (C.datum f conj) (C.lo t)) := by
  let M := (1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCapMat (C.datum f conj) (C.lo t)
  let Φ : ∀ u v : List (Fin (C.datum f conj).letters), OExpr (C.datum f conj).signature u v → Prop :=
    fun _ _ E => ∀ ℓ', (C.datum f conj).ConsistentNode laws E ℓ' → HEq ((C.datum f conj).unitOf laws E ℓ') M
  refine transfer_sigma Φ (sigma_wordCap_single C.lo (C.lo_dual_datum (f := f) (conj := conj)) t).symm ?_ ℓ hcn
  intro ℓ' hc'
  obtain ⟨g₀, hU₀, hc₀⟩ := unitOf_couponCast laws (SymPlGH.Record.Direct.datumCap (C.datum f conj) (C.lo t))
    (SymPlGH.Record.Direct.datumCap_output (C.datum f conj) (C.lo t))
    ((SymPlGH.Record.Direct.datumCap_input _ _).trans (by rw [C.lo_dual_datum (f := f) (conj := conj) t]))
    ℓ'.2.1.2.1.2.2
  have hcap := hU₀.trans (unitOf_datumCap laws (C.lo t) g₀ (hc₀ hc'.1.1.2.1))
  rw [(C.datum f conj).unitOf_comp laws _ _ ℓ' hc', (C.datum f conj).unitOf_id laws [] _ hc'.2.1, Matrix.one_mul,
    (C.datum f conj).unitOf_tensor_id_right laws _ [] ℓ'.2.1 hc'.1,
    (C.datum f conj).unitOf_tensor_id_left laws [] _ ℓ'.2.1.2.1 hc'.1.1]
  exact HEq.trans (heq_of_eq (firstOnR_passOnR_nil laws _)) hcap

include hf hc in
/-- A matrix equal, up to its words, to the genuine cup of a letter beside the regular coordinates is killed by the
readers at two different slots. -/
theorem selAt_mul_cup_heq_eq_zero (laws : (C.datum f conj).Laws) (b y' : Fin (C.datum f conj).letters)
    (hy : y' = (C.datum f conj).dual b)
    (U : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [b, y'])
      ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim []) L.K)
    (hU : HEq U ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C.datum f conj) b))
    (i j : ℕ) (hij : i ≠ j) :
    (C.datum f conj).selAt laws [b, y'] (fun k => if k = 0 then i else j) * U = 0 := by
  subst hy
  obtain rfl := eq_of_heq hU
  exact C.cupDiag_ne hf hc laws b i j hij

include hf hc in
/-- A matrix equal, up to its words, to the genuine cap of a letter beside the regular coordinates is killed by the
readers at two different slots. -/
theorem cap_heq_mul_selAt_eq_zero (laws : (C.datum f conj).Laws) (b y' : Fin (C.datum f conj).letters)
    (hy : y' = (C.datum f conj).dual b)
    (U : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [])
      ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [y', b]) L.K)
    (hU : HEq U ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCapMat (C.datum f conj) b))
    (i j : ℕ) (hij : i ≠ j) :
    U * (C.datum f conj).selAt laws [y', b] (fun k => if k = 0 then i else j) = 0 := by
  subst hy
  obtain rfl := eq_of_heq hU
  exact C.capDiag_ne hf hc laws b i j hij

include hf hc in
/-- **The readers at two different slots kill the genuine cup of the word of one letter** (Lemmas 13.19 and 14.23). -/
theorem killProp_wordCup_lo (laws : (C.datum f conj).Laws) (t : Letter) (i j : ℕ) (hij : i ≠ j) :
    KillProp (C.datum f conj) laws (optPos [some i, some j]) [] [C.lo t, C.lo (dualLetter t)]
      (wordCup C.lo 𝐜𝐮𝐩 [t]) := fun ℓ hcn => by
  rw [selAtO_pair_some_some laws (C.lo t) (C.lo (dualLetter t)) i j]
  exact selAt_mul_cup_heq_eq_zero C hf hc laws (C.lo t) _ (C.lo_dual_datum (f := f) (conj := conj) t) _
    (unitOf_wordCup_single_heq C laws t ℓ hcn) i j hij

include hf hc in
/-- **The read cup of a letter of the datum is killed by the readers of its output at two different slots**
(Lemmas 13.19, 14.23 and 14.51), for every letter: the typed read cup `readCup lo (letterCupOf lo hd) [t]`. -/
theorem readCup_single_kill (laws : (C.datum f conj).Laws) (t : Letter)
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount (𝐑𝐂 t))
    (hcn : (C.datum f conj).ConsistentNode laws (𝐑𝐂 t) ℓ) (i j : ℕ) (hij : i ≠ j) :
    (C.datum f conj).selAt laws [C.lo t, C.lo (dualLetter t)] (fun k => if k = 0 then i else j) *
      (C.datum f conj).unitOf laws (𝐑𝐂 t) ℓ = 0 :=
  readCupT_kill laws (wordCup C.lo 𝐜𝐮𝐩 [t]) (fun i j hij => killProp_wordCup_lo C hf hc laws t i j hij) ℓ hcn i j hij

include hf hc in
/-- **The readers at two different slots of its output kill the read cup of a letter of the datum**
(Lemmas 13.19, 14.23 and 14.51), as a vanishing of the readers of the output. -/
theorem killProp_readCup_single (laws : (C.datum f conj).Laws) (t : Letter) (i j : ℕ) (hij : i ≠ j) :
    KillProp (C.datum f conj) laws (optPos [some i, some j]) [] [C.lo t, C.lo (dualLetter t)]
      (readCup C.lo 𝐜𝐮𝐩 [t]) := fun ℓ hcn => by
  rw [selAtO_pair_some_some laws (C.lo t) (C.lo (dualLetter t)) i j]
  exact readCup_single_kill C hf hc laws t ℓ hcn i j hij

include hf hc in
/-- **The reader of a letter and that of its dual at one slot agree on its read cup** (Lemmas 13.19, 14.23 and
14.51), for every letter of the datum. -/
theorem outEqProp_readCup_single (laws : (C.datum f conj).Laws) (t : Letter) (n : ℕ) :
    OutEqProp (C.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) [] [C.lo t, C.lo (dualLetter t)]
      (readCup C.lo 𝐜𝐮𝐩 [t]) :=
  readCupT_outEq laws (wordCup C.lo 𝐜𝐮𝐩 [t]) (fun i j hij => killProp_wordCup_lo C hf hc laws t i j hij) n

include hf hc in
/-- **The read cap of a letter of the datum is killed by the readers of its input at two different slots**
(Lemmas 13.19, 14.23 and 14.51), for every letter: the typed read cap `readCap lo (letterCapOf lo hd) [t]`. -/
theorem readCap_single_kill (laws : (C.datum f conj).Laws) (t : Letter)
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount (𝐑𝐊 t))
    (hcn : (C.datum f conj).ConsistentNode laws (𝐑𝐊 t) ℓ) (i j : ℕ) (hij : i ≠ j) :
    (C.datum f conj).unitOf laws (𝐑𝐊 t) ℓ *
      (C.datum f conj).selAt laws [C.lo (dualLetter t), C.lo t] (fun k => if k = 0 then i else j) = 0 :=
  readCapT_kill laws (wordCap C.lo 𝐜𝐚𝐩 [t])
    (fun i j hij ℓk hk => cap_heq_mul_selAt_eq_zero C hf hc laws (C.lo t) _
      (C.lo_dual_datum (f := f) (conj := conj) t) _ (unitOf_wordCap_single_heq C laws t ℓk hk) i j hij) ℓ hcn i j hij

include hf hc in
/-- **The reader of the dual letter and that of the letter at one slot agree before its read cap** (Lemmas 13.19,
14.23 and 14.51), for every letter of the datum. -/
theorem inEqProp_readCap_single (laws : (C.datum f conj).Laws) (t : Letter) (n : ℕ) :
    InEqProp (C.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) [C.lo (dualLetter t), C.lo t] []
      (readCap C.lo 𝐜𝐚𝐩 [t]) :=
  readCapT_inEq laws (wordCap C.lo 𝐜𝐚𝐩 [t])
    (fun i j hij ℓk hk => cap_heq_mul_selAt_eq_zero C hf hc laws (C.lo t) _
      (C.lo_dual_datum (f := f) (conj := conj) t) _ (unitOf_wordCap_single_heq C laws t ℓk hk) i j hij) n

include hf hc in
/-- A matrix equal, up to its words, to the genuine cap of a letter beside the regular coordinates has a right inverse
after the readers at a slot of the dual letter meeting every block on the left. -/
theorem exists_cap_heq_sel_rightInv (laws : (C.datum f conj).Laws) (M : MoritaLines (C.datum f conj) laws)
    (b y' : Fin (C.datum f conj).letters) (hy : y' = (C.datum f conj).dual b)
    (U : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [])
      ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [y', b]) L.K)
    (hU : HEq U ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCapMat (C.datum f conj) b))
    (n : ℕ) (hn : n < (C.datum f conj).readerCount y') (hn' : n < (C.datum f conj).readerCount b)
    (hrow : ∀ c, ∃ c', 0 < M.mult y' ⟨n, hn⟩ c c') :
    ∃ Z : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [y', b])
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim []) L.K,
      U * (C.datum f conj).selAt laws [y', b] (fun k => if k = 0 then n else n) * Z = 1 := by
  subst hy
  obtain rfl := eq_of_heq hU
  exact exists_datumCapE_sel_rightInv C hf hc laws M b n hn hn' hrow

include hf hc in
/-- **The read cap of a letter of the datum has a right inverse at labels reading a matched slot** (Lemma 14.51), for
every letter: when the readers of its input read the slot `n` at both letters, `n` a slot of the dual letter meeting
every block on the left. -/
theorem exists_readCap_single_rightInv (laws : (C.datum f conj).Laws) (M : MoritaLines (C.datum f conj) laws)
    (t : Letter) (n : ℕ) (hn : n < (C.datum f conj).readerCount (C.lo (dualLetter t)))
    (hn' : n < (C.datum f conj).readerCount (C.lo t))
    (hrow : ∀ c, ∃ c', 0 < M.mult (C.lo (dualLetter t)) ⟨n, hn⟩ c c')
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount (𝐑𝐊 t))
    (hcn : (C.datum f conj).ConsistentNode laws (𝐑𝐊 t) ℓ)
    (h0 : readsPos (R := C.datum f conj) [C.lo (dualLetter t), C.lo t] ℓ.2.1 0 = n)
    (h1 : readsPos (R := C.datum f conj) [C.lo (dualLetter t), C.lo t] ℓ.2.1 1 = n) :
    ∃ Z : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [C.lo (dualLetter t), C.lo t])
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim []) L.K,
      (C.datum f conj).unitOf laws (𝐑𝐊 t) ℓ * Z = 1 := by
  obtain ⟨Z, hZ⟩ := exists_cap_heq_sel_rightInv C hf hc laws M (C.lo t) _
    (C.lo_dual_datum (f := f) (conj := conj) t) _ (unitOf_wordCap_single_heq C laws t ℓ.2.2 hcn.2.1) n hn hn' hrow
  refine ⟨Z, ?_⟩
  have hU := unitOf_readCapT laws (y' := C.lo (dualLetter t)) (y := C.lo t) (wordCap C.lo 𝐜𝐚𝐩 [t]) ℓ hcn
  have hS := selAt_pair_eq_ite laws (C.lo (dualLetter t)) (C.lo t)
    (readsPos (R := C.datum f conj) [C.lo (dualLetter t), C.lo t] ℓ.2.1)
  rw [h0, h1] at hS
  refine (congrArg (· * Z) hU).trans ?_
  rw [hS]
  exact hZ

end Datum

end SymPlGH.Paper.StepsDiscs
