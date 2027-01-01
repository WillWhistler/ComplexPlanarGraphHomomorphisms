module

public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordPlusEntryProbeCoupons
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTablesOf
public import SymPlGH.Paper.Section14RecordPlusEntryTablesIsland
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsBank

/-!
# The tables of the entries of the expansion on a covering ledger

The entries of the table of the expansion `D⁺` (Lemma 14.37) are computed over tables of the row evaluator at the
Morita lines of the typed datum of the expansion (`plusML`). The tables are those of the island evaluation of `D⁺`
(Section 14.10, 'The table'; `exists_islandTablesL_factorsRowsG`), at the coupon matrix of the islands (`plusMatP`),
on the island input read off the route and the further keys (`plusIslandEx`, `plusIslandFx`, the gate family of the
strips `plusStripGate` with its labels `plusGateLabelsAt`, the bound `plusIslandK`): they are fixed with

* the bank of the full rows at the lifts (`plusBankRep`), each at one input block and one output column, holding every
  multiple of a full bank vector of two stored lists (`exists_fullRowBankL_blocks`);
* the rows paid by the ledger (`plusRowsAt`): the rows of the leaves of the typed datum, of the identities at the lifts
  of the empty word and of one letter, and of the occurrences read at their output;
* the probe bank of the transports (`plusProbeBank`) followed by the bank of the probe rows of the islands
  (`plusIslandBank`), joined in `plusTabBankRep`;
* a finite family `Gx` of local maps of the typed datum whose local matrices the probe tables hold.

There is a finite set of nonzero factors of the record field (`plusEntryF`) such that on every ledger whose values
contain them the tables (`plusTabsAt`), the probe tables (`plusPtAt`) and the read tables (`plusRdAt`) pay the
coefficients of the rows of the occurrences and of the paid rows, hold the lines of the bank and the read rows of the
probe tables, whose representatives are reduced, and hold the local matrices of `Gx` and the probe rows of the
identities of one letter (`plusTabsAt_spec`); the lines of the probe tables contain those of the probe bank
(`plusPtAt_probeBank`) and of the bank of the islands (`plusPtAt_islandBank`), and the probe tables hold the local
matrices of the local expressions, of the gates and of the identities at the ports of at most `plusIslandK` letters,
and represent the probe rows of the leaf expressions and of the identities of one letter of the datum, at the lifts
(`plusPtAt_island`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

/-! ## A local map of every input word -/

section Gate

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} (RD : RecordDatum L₀)

/-- The cup of a datum letter as an expression. -/
def cupExprAt (a : Fin RD.letters) :
    SymPlGH.Evaluation.Odd.Record.Expr RD.signature [] [a, RD.dual a] :=
  castSource (datumCup_input RD a) (castTarget (datumCup_output RD a)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup RD a)))

/-- The labels of an expression moved along an equality of its output word. -/
def castTargetLabels {G : Type} {n : ℕ} {S : CouponSignature n} (readers : Fin n → ℕ) {u v v' : List (Fin n)}
    (h : v = v') (e : OExpr S u v) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers e →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers (castTarget h e) := by
  subst h
  exact id

/-- The words of the local map of an input word `Q` at a letter `a`: the two cups of `a` beside `Q`. -/
theorem cupsWord_eq (a : Fin RD.letters) (Q : List (Fin RD.letters)) :
    [a, RD.dual a] ++ (Q ++ [a, RD.dual a]) = [a] ++ ((RD.dual a :: (Q ++ [a])) ++ [RD.dual a]) := by
  simp

/-- **A local map of every input word**: the cups of a letter on both sides of the word, from `Q` to
`a (a* Q a) a*`. -/
def cupsGate (a : Fin RD.letters) (Q : List (Fin RD.letters)) :
    SymPlGH.Evaluation.Odd.Record.Expr RD.signature Q ([a] ++ ((RD.dual a :: (Q ++ [a])) ++ [RD.dual a])) :=
  castSource (List.append_nil Q) (castTarget (cupsWord_eq RD a Q)
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (cupExprAt RD a)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id Q) (cupExprAt RD a) :
        SymPlGH.Evaluation.Odd.Record.Expr RD.signature (Q ++ []) (Q ++ [a, RD.dual a])) :
      SymPlGH.Evaluation.Odd.Record.Expr RD.signature ([] ++ (Q ++ [])) ([a, RD.dual a] ++ (Q ++ [a, RD.dual a]))))

/-- The labels `1` of the local map of an input word. -/
def cupsGateLabels {G : Type} [One G] (readers : Fin RD.letters → ℕ) (a : Fin RD.letters)
    (Q : List (Fin RD.letters)) : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers (cupsGate RD a Q) :=
  castSourceLabels readers (List.append_nil Q) _ (castTargetLabels readers (cupsWord_eq RD a Q) _
    (1, castSourceLabels readers (datumCup_input RD a) _ (castTargetLabels readers (datumCup_output RD a) _ 1),
      (1, 1, castSourceLabels readers (datumCup_input RD a) _ (castTargetLabels readers (datumCup_output RD a) _ 1))))

end Gate

section Route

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

/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X R ex
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

/-! ## The bank of the full rows at the lifts -/

/-- **The bank of the full rows at the lifts of the expansion** (`exists_fullRowBankL_blocks` at the Morita lines and
the twists of the expansion). -/
theorem plusRowBank_exists : ∃ (n : ℕ) (rep : Fin n → (plusML X R ex).FullRow)
    (inBlock outCol : Fin n → Fin (plusML X R ex).blocks),
    (∀ r, rep r ≠ 0) ∧ (∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r) ∧ (∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r) ∧
      ∀ (g₁ : (𝐑𝐓).Perms) (t₁ : 𝐇) (g₂ : (𝐑𝐓).Perms) (t₂ : 𝐇) (x₀ z₀ x z : (plusML X R ex).UnitIdx)
        (μ : (routeLetters X).K.K),
        InRowBank rep (μ • (plusML X R ex).fullBankVecM (storedList (𝐑𝐓) (plusTwist X R ex) g₁ t₁)
          (storedList (𝐑𝐓) (plusTwist X R ex) g₂ t₂) x₀ z₀ x z) :=
  exists_fullRowBankL_blocks (plusML X R ex) (plusTwist X R ex)

/-- The number of the representatives of the bank. -/
def plusBankN : ℕ := (plusRowBank_exists X R ex).choose
/-- The representatives of the bank. -/
def plusBankRep : Fin (plusBankN X R ex) → (plusML X R ex).FullRow := (plusRowBank_exists X R ex).choose_spec.choose
/-- The input blocks of the representatives. -/
def plusBankIn : Fin (plusBankN X R ex) → Fin (plusML X R ex).blocks :=
  (plusRowBank_exists X R ex).choose_spec.choose_spec.choose
/-- The output columns of the representatives. -/
def plusBankOut : Fin (plusBankN X R ex) → Fin (plusML X R ex).blocks :=
  (plusRowBank_exists X R ex).choose_spec.choose_spec.choose_spec.choose

theorem plusBankRep_ne (r : Fin (plusBankN X R ex)) : plusBankRep X R ex r ≠ 0 :=
  (plusRowBank_exists X R ex).choose_spec.choose_spec.choose_spec.choose_spec.1 r
theorem plusBankRep_in (r : Fin (plusBankN X R ex)) (q) (h : plusBankRep X R ex r q ≠ 0) :
    q.1.1 = plusBankIn X R ex r :=
  (plusRowBank_exists X R ex).choose_spec.choose_spec.choose_spec.choose_spec.2.1 r q h
theorem plusBankRep_out (r : Fin (plusBankN X R ex)) (q) (h : plusBankRep X R ex r q ≠ 0) :
    q.2.2.1 = plusBankOut X R ex r :=
  (plusRowBank_exists X R ex).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 r q h
/-- **Every multiple of a full bank vector of two stored lists lies in the bank of the expansion.** -/
theorem plusBankRep_bank (g₁ : (𝐑𝐓).Perms) (t₁ : 𝐇) (g₂ : (𝐑𝐓).Perms) (t₂ : 𝐇)
    (x₀ z₀ x z : (plusML X R ex).UnitIdx) (μ : (routeLetters X).K.K) :
    InRowBank (plusBankRep X R ex) (μ • (plusML X R ex).fullBankVecM (storedList (𝐑𝐓) (plusTwist X R ex) g₁ t₁)
      (storedList (𝐑𝐓) (plusTwist X R ex) g₂ t₂) x₀ z₀ x z) :=
  (plusRowBank_exists X R ex).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 g₁ t₁ g₂ t₂ x₀ z₀ x z μ

/-! ## The rows paid by the ledger -/

/-- **The full rows at the lifts of the nodes of the expansion** (the rows of the walk). -/
abbrev plusRowL : 𝐇 → ∀ {u v : List (Fin (plusRD X R ex).letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐑𝐓).Perms (𝐫𝐝) e → (𝐑𝐓).Perms → 𝐇 →
    ∀ tu tv : List (Σ a : Fin (plusRD X R ex).letters, Fin ((𝐫𝐝) a)), tu.map Sigma.fst = u →
      tv.map Sigma.fst = v → Fin (plusML X R ex).blocks → (plusML X R ex).FullRow :=
  fun ρ {_u _v} e ℓ h s tu tv eu ev c => (plusWL X R ex).fullRowOfL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐦𝐚𝐭) (plusTwist X R ex)
    (plusML_size_pos X R ex) ρ e ℓ h s tu tv eu ev c

/-- **The rows of the identities at the lifts of the empty word and of one letter**: finitely many. -/
def plusIdRowsL : Set (plusML X R ex).FullRow :=
  Set.range (fun p : 𝐇 × (𝐑𝐓).Perms × 𝐇 × Fin (plusML X R ex).blocks =>
    (plusWL X R ex).idRowL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex)
      (plusML_size_pos X R ex) p.1 p.2.1 p.2.2.1 [] p.2.2.2) ∪
  Set.range (fun p : 𝐇 × (𝐑𝐓).Perms × 𝐇 × (Σ a : Fin (plusRD X R ex).letters, Fin ((𝐫𝐝) a)) ×
      Fin (plusML X R ex).blocks =>
    (plusWL X R ex).idRowL (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusRD X R ex).signature (𝐦𝐚𝐭) (plusTwist X R ex)
      (plusML_size_pos X R ex) p.1 p.2.1 p.2.2.1 [p.2.2.2.1] p.2.2.2.2)

theorem plusIdRowsL_finite : (plusIdRowsL X R ex).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

/-- **The rows paid by the ledger**: the rows of the leaves of the typed datum, of the identities at the lifts and of
the occurrences read at their output. -/
def plusRowsAt : Set (plusML X R ex).FullRow :=
  routeLeafRows (plusWL X R ex) (plusML_size_pos X R ex) ∪ (plusIdRowsL X R ex ∪
    occReadRows (S := (plusRD X R ex).signature) (H := 𝐇) (readers := 𝐫𝐝) (plusRowL X R ex))

theorem plusRowsAt_finite : (plusRowsAt X R ex).Finite :=
  (routeLeafRows_finite (plusWL X R ex) (plusML_size_pos X R ex)).union
    ((plusIdRowsL_finite X R ex).union (occReadRows_finite (S := (plusRD X R ex).signature) (H := 𝐇)
      (readers := 𝐫𝐝) (plusRowL X R ex)))

/-! ## The banks of the probe rows -/

/-- The coupon matrix of the islands. -/
local notation "𝐦𝐏" => plusMatP X R ex

/-- **The bank of the probe rows of the islands** at the coupon matrix of the islands. -/
abbrev plusIslandBank : PlusProbeFamily X R ex := plusIslandBankAt X R ex (plusMatP X R ex)

/-- The number of the rows of the probe bank of the transports and of the bank of the islands. -/
def plusTabBankN : ℕ := plusProbeN X R ex + (plusIslandBank X R ex).1

/-- **The probe bank of the transports followed by the bank of the probe rows of the islands.** -/
def plusTabBankRep : Fin (plusTabBankN X R ex) → (plusML X R ex).PRow :=
  Fin.append (plusProbeRep X R ex) (plusIslandBank X R ex).2.1

/-- The input words of the joined bank. -/
def plusTabBankWord : Fin (plusTabBankN X R ex) → List (Fin (plusTDatum X R ex).letters) :=
  Fin.append (plusProbeWord X R ex) (plusIslandBank X R ex).2.2.1

/-- The left output blocks of the joined bank. -/
def plusTabBankLeft : Fin (plusTabBankN X R ex) → Fin (plusML X R ex).blocks :=
  Fin.append (plusProbeLeft X R ex) (plusIslandBank X R ex).2.2.2.1

/-- The output columns of the joined bank. -/
def plusTabBankCol : Fin (plusTabBankN X R ex) → Fin (plusML X R ex).blocks :=
  Fin.append (plusProbeCol X R ex) (plusIslandBank X R ex).2.2.2.2

theorem plusTabBankRep_ne (r : Fin (plusTabBankN X R ex)) : plusTabBankRep X R ex r ≠ 0 :=
  Fin.addCases (fun r => by
      show Fin.append (plusProbeRep X R ex) (plusIslandBank X R ex).2.1 (Fin.castAdd _ r) ≠ 0
      rw [Fin.append_left]; exact plusProbeRep_ne X R ex r)
    (fun r => by
      show Fin.append (plusProbeRep X R ex) (plusIslandBank X R ex).2.1 (Fin.natAdd _ r) ≠ 0
      rw [Fin.append_right]; exact (plusIslandBankAt_laws X R ex (plusMatP X R ex)).1 r) r

theorem plusTabBankRep_supp (r : Fin (plusTabBankN X R ex))
    (p : Σ u : List (Fin (plusTDatum X R ex).letters), (plusML X R ex).BasisIdx u) (o q : (plusML X R ex).UnitIdx)
    (h : plusTabBankRep X R ex r p o q ≠ 0) :
    p.1 = plusTabBankWord X R ex r ∧ o.1 = plusTabBankLeft X R ex r ∧ q.1 = plusTabBankCol X R ex r := by
  revert h
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r
  · intro h
    simp only [plusTabBankRep, plusTabBankWord, plusTabBankLeft, plusTabBankCol, Fin.append_left] at h ⊢
    exact plusProbeRep_supp X R ex r p o q h
  · intro h
    simp only [plusTabBankRep, plusTabBankWord, plusTabBankLeft, plusTabBankCol, Fin.append_right] at h ⊢
    exact (plusIslandBankAt_laws X R ex (plusMatP X R ex)).2 r p o q h

theorem inLinesP_plusTabBankRep_left {x : (plusML X R ex).PRow} (h : InLinesP (plusProbeRep X R ex) x) :
    InLinesP (plusTabBankRep X R ex) x := by
  rcases h with h | ⟨s, r, hs, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, Fin.castAdd _ r, hs, by
      show x = s • Fin.append (plusProbeRep X R ex) (plusIslandBank X R ex).2.1 (Fin.castAdd _ r)
      rw [Fin.append_left]; exact e⟩

theorem inLinesP_plusTabBankRep_right {x : (plusML X R ex).PRow} (h : InLinesP (plusIslandBank X R ex).2.1 x) :
    InLinesP (plusTabBankRep X R ex) x := by
  rcases h with h | ⟨s, r, hs, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, Fin.natAdd _ r, hs, by
      show x = s • Fin.append (plusProbeRep X R ex) (plusIslandBank X R ex).2.1 (Fin.natAdd _ r)
      rw [Fin.append_right]; exact e⟩

/-! ## The tables on a covering ledger -/

variable {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (𝐑𝐓).signature u v)

/-- **The tables of the entries of the expansion exist on every ledger covering a finite set of nonzero factors**
(`exists_islandTablesL_factorsRowsG` at the coupon matrix of the islands, on the island input of the route and the
further keys, with the probe bank of the transports followed by the bank of the islands). -/
theorem plusTables_exists : type_of% (exists_islandTablesL_factorsRowsG (𝐓𝐋𝐔) (mat := 𝐦𝐏) (A := plusTwist X R ex)
    (hreaders := 𝐡𝐫) (plusMLs X R ex) (plusRowL X R ex)
    (plusBankN X R ex) (plusBankRep X R ex) (plusBankRep_ne X R ex) (plusBankIn X R ex) (plusBankOut X R ex)
    (plusBankRep_in X R ex) (plusBankRep_out X R ex) (plusTabBankN X R ex) (plusTabBankRep X R ex)
    (plusTabBankRep_ne X R ex) (plusTabBankWord X R ex) (plusTabBankLeft X R ex) (plusTabBankCol X R ex)
    (plusTabBankRep_supp X R ex) (plusIslandEx X R ex) (plusIslandFx X R ex) (farOf (routeLine X R) (plusGateL₀ X R))
    (dualOf (plusRD X R ex) (routeLine X R) (plusGateL₀ X R))
    (portNext (plusRD X R ex) (routeLine X R) (plusGateL₀ X R)
      (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R)))
    (plusStripGate X R ex) (plusGateLabelsAt X R ex 𝐦𝐏) (plusIslandK X R ex) Gx (plusRowsAt X R ex)
    (plusRowsAt_finite X R ex)) :=
  exists_islandTablesL_factorsRowsG (𝐓𝐋𝐔) (mat := 𝐦𝐏) (A := plusTwist X R ex)
    (hreaders := 𝐡𝐫) (plusMLs X R ex) (plusRowL X R ex)
    (plusBankN X R ex) (plusBankRep X R ex) (plusBankRep_ne X R ex) (plusBankIn X R ex) (plusBankOut X R ex)
    (plusBankRep_in X R ex) (plusBankRep_out X R ex) (plusTabBankN X R ex) (plusTabBankRep X R ex)
    (plusTabBankRep_ne X R ex) (plusTabBankWord X R ex) (plusTabBankLeft X R ex) (plusTabBankCol X R ex)
    (plusTabBankRep_supp X R ex) (plusIslandEx X R ex) (plusIslandFx X R ex) (farOf (routeLine X R) (plusGateL₀ X R))
    (dualOf (plusRD X R ex) (routeLine X R) (plusGateL₀ X R))
    (portNext (plusRD X R ex) (routeLine X R) (plusGateL₀ X R)
      (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R)))
    (plusStripGate X R ex) (plusGateLabelsAt X R ex 𝐦𝐏) (plusIslandK X R ex) Gx (plusRowsAt X R ex)
    (plusRowsAt_finite X R ex)

/-- **The factors of the tables of the entries of the expansion**, chosen once. -/
def plusEntryF : Set (routeLetters X).K.K := (plusTables_exists X R ex Gx).choose

theorem plusEntryF_finite : (plusEntryF X R ex Gx).Finite := (plusTables_exists X R ex Gx).choose_spec.1

theorem zero_not_mem_plusEntryF : (0 : (routeLetters X).K.K) ∉ plusEntryF X R ex Gx :=
  (plusTables_exists X R ex Gx).choose_spec.2.1

variable {Λ : Type} [CommGroup Λ] (val : Λ →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)

/-- The tables on a ledger covering the factors. -/
local notation "TKP" => (plusTables_exists X R ex Gx).choose_spec.2.2 val hval

/-- **The tables of the entries on a covering ledger**, chosen once. -/
def plusTabsAt : EvenTables (plusML X R ex) (plusML_size_pos X R ex) Λ val := (TKP).choose

/-- **The probe tables of the entries on a covering ledger**, chosen once. -/
def plusPtAt : ProbeTables (plusML X R ex) (plusML_size_pos X R ex) Λ val := (TKP).choose_spec.choose

/-- **The read tables of the probe tables in the tables of the entries**, chosen once. -/
def plusRdAt : ReadTables (plusPtAt X R ex Gx val hval) (plusTabsAt X R ex Gx val hval) :=
  (TKP).choose_spec.choose_spec.choose

/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X R ex Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X R ex Gx val hval

/-- **The facts of the chosen tables** (`exists_islandTablesL_factorsRowsG`): the ledger pays the coefficients of the
rows of the occurrences, their conjugates and the coefficients of the paid rows; the lines of the bank are lines of
the tables; the read rows of the probe tables lie in the lines of the tables; the probe representatives are reduced;
the probe tables hold the local matrices of the members of `Gx` and represent the probe rows of the identities of one
letter. -/
theorem plusTabsAt_spec :
    (∀ c ∈ couponScales (plusRowL X R ex) (𝐓𝐛).rep, ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : _) = c) ∧
    (∀ c ∈ couponScales (plusRowL X R ex) (𝐓𝐛).rep, ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : _) = (𝐑𝐓).conj c) ∧
    (∀ c ∈ rowScales (plusRowsAt X R ex) (𝐓𝐛).rep, ∃ g : Λ, ((val g : (routeLetters X).K.Kˣ) : _) = c) ∧
    (∀ x, InLines (plusBankRep X R ex) x → InLines (𝐓𝐛).rep x) ∧
    (∀ (x : Σ a : Fin (𝐑𝐓).letters, Fin ((𝐑𝐓).readerCount a)) (c : Fin (plusML X R ex).blocks) (r : Fin (𝐏𝐭).n),
      InLines (𝐓𝐛).rep ((plusML X R ex).readRow (plusML_size_pos X R ex) [x] rfl c ((𝐏𝐭).rep r))) ∧
    ReducedLinesP (𝐏𝐭).rep ∧
    (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount E.2.2) (h : (𝐑𝐓).Perms),
      ∃ a, (𝐏𝐭).lrep a = (plusMLs X R ex).lmat E.2.2 ℓ h ∧ (𝐏𝐭).lout a = E.2.1) ∧
    (∀ (x : Σ a : Fin (𝐑𝐓).letters, Fin ((𝐑𝐓).readerCount a)) (t : (𝐑𝐓).Perms) (c : Fin (plusML X R ex).blocks),
      ∃ e : (𝐏𝐭).Entry, (𝐏𝐭).Represents e
        ((plusMLs X R ex).prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c)) := by
  obtain ⟨hcs, hcc, hrs, hTb, -, hRd, hred, -, -, -, -, -, hcGx, hcIT⟩ := (TKP).choose_spec.choose_spec.choose_spec
  exact ⟨hcs, hcc, hrs, hTb, hRd, hred, hcGx, hcIT⟩

/-- **The lines of the probe tables contain the lines of the probe bank of the transports.** -/
theorem plusPtAt_probeBank : ∀ x, InLinesP (plusProbeRep X R ex) x → InLinesP (𝐏𝐭).rep x := fun x hx =>
  (TKP).choose_spec.choose_spec.choose_spec.2.2.2.2.1 x (inLinesP_plusTabBankRep_left X R ex hx)

/-- **The lines of the probe tables contain the lines of the bank of the islands.** -/
theorem plusPtAt_islandBankLines : ∀ x, InLinesP (plusIslandBank X R ex).2.1 x → InLinesP (𝐏𝐭).rep x := fun x hx =>
  (TKP).choose_spec.choose_spec.choose_spec.2.2.2.2.1 x (inLinesP_plusTabBankRep_right X R ex hx)

/-- **The lines of the probe tables contain the probe rows at the lifts at the coupon matrix of the islands** at the
input words of at most `plusIslandK + 2` letters, when the probe rows at the lifts there lie in one finite bank. -/
theorem plusPtAt_islandBank
    (hB : (𝐓𝐋𝐔).ProbeRowBankL 𝐦𝐏 (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex) (plusIslandK X R ex + 2)) :
    ∀ (ρ : 𝐇) {u v : List (Fin (plusRD X R ex).letters)}
      (e : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X R ex).signature u v)
      (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐫𝐝) e), u.length ≤ plusIslandK X R ex + 2 →
      ∀ (h : (𝐑𝐓).Perms) (s : 𝐇) (sv : SelWord (𝐑𝐓)) (ev : sv.letters = (𝐓𝐋𝐔).word v (leftLift (𝐓𝐋𝐔).σ v ρ)),
      (∀ x ∈ sv, (plusML X R ex).isLine x.1) → ∀ c : Fin (plusML X R ex).blocks,
      InLinesP (𝐏𝐭).rep ((plusMLs X R ex).mrow ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) 𝐦𝐏 (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u ρ * s) ρ e ℓ h s) sv ev c) := fun ρ {_u _v} e ℓ hu h s sv ev hl c =>
  plusPtAt_islandBankLines X R ex Gx val hval _ (plusIslandBankAt_bank X R ex 𝐦𝐏 hB ρ e ℓ hu h s sv ev hl c)

/-- **The probe tables of the island evaluation** (`exists_islandTablesL_factorsRowsG`): at the coupon matrix of the
islands, at every lift, labelling, label and twist, the probe tables hold the local matrices of the local expressions,
of the gates of the strips and of the identities at the ports of at most `plusIslandK` letters, and represent the
probe rows of the leaf expressions and of the identities of one letter of the datum. -/
theorem plusPtAt_island :
    (∀ E, (∃ i, plusIslandEx X R ex i = E) → ∀ (ρ : 𝐇) (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐫𝐝) E.2.2) (h : (𝐑𝐓).Perms)
      (s : 𝐇), ∃ a, (𝐏𝐭).lrep a = (plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) 𝐦𝐏 (plusTwist X R ex)
          (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ E.1 ρ * s) ρ E.2.2 ℓ h s) ∧
        (𝐏𝐭).lout a = (𝐓𝐋𝐔).word E.2.1 (leftLift (𝐓𝐋𝐔).σ E.2.1 ρ)) ∧
    (∀ a Q (ρ : 𝐇) (h : (𝐑𝐓).Perms) (s : 𝐇), Q.length ≤ plusIslandK X R ex → ∃ a',
      (𝐏𝐭).lrep a' = (plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) 𝐦𝐏 (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ Q ρ * s) ρ (plusStripGate X R ex a Q) (plusGateLabelsAt X R ex 𝐦𝐏 a Q) h s) ∧
      (𝐏𝐭).lout a' = (𝐓𝐋𝐔).word (([farOf (routeLine X R) (plusGateL₀ X R) a] : List (Fin (plusRD X R ex).letters)) ++
          (portNext (plusRD X R ex) (routeLine X R) (plusGateL₀ X R)
            (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R)) a Q ++
            [dualOf (plusRD X R ex) (routeLine X R) (plusGateL₀ X R) a]))
        (leftLift (𝐓𝐋𝐔).σ (([farOf (routeLine X R) (plusGateL₀ X R) a] : List (Fin (plusRD X R ex).letters)) ++
          (portNext (plusRD X R ex) (routeLine X R) (plusGateL₀ X R)
            (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R)) a Q ++
            [dualOf (plusRD X R ex) (routeLine X R) (plusGateL₀ X R) a])) ρ)) ∧
    (∀ Q (ρ : 𝐇) (h : (𝐑𝐓).Perms) (s : 𝐇), Q.length ≤ plusIslandK X R ex → ∃ a,
      (𝐏𝐭).lrep a = (plusMLs X R ex).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) 𝐦𝐏 (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ Q ρ * s) ρ (SymPlGH.Evaluation.Odd.Record.Expr.id Q) 1 h s) ∧
      (𝐏𝐭).lout a = (𝐓𝐋𝐔).word Q (leftLift (𝐓𝐋𝐔).σ Q ρ)) ∧
    (∀ E, (∃ i, plusIslandFx X R ex i = E) → ∀ (ρ : 𝐇) (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐫𝐝) E.2.2) (h : (𝐑𝐓).Perms)
      (s : 𝐇) (sv : SelWord (𝐑𝐓)) (ev : sv.letters = (𝐓𝐋𝐔).word E.2.1 (leftLift (𝐓𝐋𝐔).σ E.2.1 ρ))
      (col : Fin (plusML X R ex).blocks),
      ∃ x : (𝐏𝐭).Entry, (𝐏𝐭).Represents x ((plusMLs X R ex).mrow ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) 𝐦𝐏
        (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ E.1 ρ * s) ρ E.2.2 ℓ h s) sv ev col)) ∧
    (∀ (x : Σ a : Fin (plusRD X R ex).letters, Fin ((𝐫𝐝) a)) (t : (𝐑𝐓).Perms) (g ρ : 𝐇)
      (c : Fin (plusML X R ex).blocks),
      ∃ e : (𝐏𝐭).Entry, (𝐏𝐭).Represents e ((plusMLs X R ex).mrow ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) 𝐦𝐏
        (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [x.1] ρ * g) ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t g)
        ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) [x] (leftLift (𝐓𝐋𝐔).σ [x.1] ρ))
        ((𝐓𝐋𝐔).letters_selWord (𝐫𝐝) (𝐡𝐫) [x] _ rfl) c)) := by
  obtain ⟨-, -, -, -, -, -, -, hc_l, hcG, hcId, hcF, hcI, -, -⟩ := (TKP).choose_spec.choose_spec.choose_spec
  exact ⟨hc_l, hcG, hcId, hcF, hcI⟩

end Route

end SymPlGH.Paper.Section14Record
