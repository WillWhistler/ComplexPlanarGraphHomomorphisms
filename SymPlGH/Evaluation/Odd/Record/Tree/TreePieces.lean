module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeCorrect
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStatesFlat
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSteps

/-!
# The partial trees of a tree state as juxtapositions of complete parts

Lemmas 12.7, 12.8, 15.18 and 15.24 and Theorem 15.20.

Before step `j` of a flat tree state, its partial tree (`treePart`) juxtaposes the maximal subexpressions all
of whose steps have been carried out (`piecesT`): a part whose first step is still to come is an identity of
the empty word and adds nothing, a composite whose layer step is still to come is its state, and in a
juxtaposition the right part is complete while the left part is under construction. Each complete part is a
flat tree state and is represented by its distributed tree (`treeOf_rep_flat`); hence the list of these trees
represents the partial tree in codes (`codeRep_treePart`): at the lines `r`, `τ` and the letter codes of `x`
its entry is the product of the values of the trees with the lines of `R` (`partsChain`), the letters being
taken tree by tree, or else the partial tree vanishes because some complete part vanishes by rule 1.

* `optAll`, `wordCodes_append`.
* `lettersL`, `partsChain`, `partsChain_append`, `TreeFacts`, `CodeRepL`, `CodeRepO`.
* `codeRepO_of_flatRep`, `codeRepO_tensor`, `termX_idLeft`.
* `piecesT`, `codeRep_treePart`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- **The values of a list of options**, when all of them are present. -/
def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | o :: os => o.bind fun a => (optAll os).map (a :: ·)

/-- Collecting the options of a concatenation collects both parts. -/
theorem optAll_append {α : Type} : ∀ (os os' : List (Option α)),
    optAll (os ++ os') = (optAll os).bind fun as => (optAll os').map (as ++ ·)
  | [], os' => by
    simp only [List.nil_append, optAll, Option.bind_some, List.nil_append]
    cases optAll os' <;> rfl
  | o :: os, os' => by
    cases o with
    | none => rfl
    | some a =>
      simp only [List.cons_append, optAll, Option.bind_some, optAll_append os os']
      cases optAll os with
      | none => rfl
      | some as =>
        simp only [Option.bind_some, Option.map_some]
        cases optAll os' <;> rfl

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The letter codes of a concatenation** are those of its two parts. -/
theorem wordCodes_append : ∀ (w w' : List (Fin R.letters)) (x : WordIdx R.letterDim (w ++ w')),
    R.wordCodes (w ++ w') x =
      R.wordCodes w (appendEquiv R.letterDim w w' x).1 ++ R.wordCodes w' (appendEquiv R.letterDim w w' x).2
  | [], w', x => by
    rw [appendEquiv_nil_apply]
    rfl
  | a :: w, w', (y, x) => by
    rw [appendEquiv_cons_apply]
    change y.val :: R.wordCodes (w ++ w') x = y.val :: R.wordCodes w (appendEquiv R.letterDim w w' x).1 ++ _
    rw [wordCodes_append w w' x]
    rfl

/-! ## Products of trees with the lines of `R` -/

/-- **The number of letters of a list of trees** with the types of their leaf positions. -/
def lettersL (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) : ℕ :=
  (As.map fun A => R.nLetters A.2).sum

/-- **The word of the letters of a list of trees**, tree by tree. -/
def wordL (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) : List (Fin R.letters) :=
  (As.map fun A => A.2.filterMap id).flatten

/-- The word of a concatenation of parts is the concatenation. -/
theorem wordL_append (As Bs : List (DTree (DNode R) × List (Option (Fin R.letters)))) :
    R.wordL (As ++ Bs) = R.wordL As ++ R.wordL Bs := by
  simp [wordL]

/-- The word of the parts has one entry per letter. -/
theorem length_wordL (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) :
    (R.wordL As).length = R.lettersL As := by
  simp [wordL, lettersL, nLetters, List.length_flatten, Function.comp_def]

/-- **The chain through a list of trees**: the product of the values of the trees with the lines of `R` at their
two ends (`semA`), from the line `σL` to the line `σR`, the letter codes `xs` taken tree by tree. -/
def partsChain : List (DTree (DNode R) × List (Option (Fin R.letters))) → ℕ → ℕ → List ℕ → L.K
  | [], σL, σR, _ => if σL = σR then 1 else 0
  | A :: As, σL, σR, xs => ∑ μ ∈ Finset.range R.rdim,
      R.semA laws A.1 A.2 0 σL μ (xs.take (R.nLetters A.2)) * partsChain As μ σR (xs.drop (R.nLetters A.2))

/-- **The chain through a concatenation of lists of trees** passes one line between the two parts. -/
theorem partsChain_append : ∀ (As Bs : List (DTree (DNode R) × List (Option (Fin R.letters)))) (σL σR : ℕ)
    (xs ys : List ℕ), σL < R.rdim → xs.length = R.lettersL As →
    R.partsChain laws (As ++ Bs) σL σR (xs ++ ys) =
      ∑ μ ∈ Finset.range R.rdim, R.partsChain laws As σL μ xs * R.partsChain laws Bs μ σR ys
  | [], Bs, σL, σR, xs, ys, hL, hx => by
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa [lettersL] using hx)
    subst hxs
    simp only [List.nil_append, partsChain, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range, hL,
      ↓reduceIte]
  | A :: As, Bs, σL, σR, xs, ys, hL, hx => by
    have hx' : xs.length = R.nLetters A.2 + R.lettersL As := by simpa [lettersL] using hx
    have hn : R.nLetters A.2 ≤ xs.length := by omega
    simp only [List.cons_append, partsChain]
    rw [List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
    rw [Finset.sum_congr rfl fun μ hμ => by
      rw [partsChain_append As Bs μ σR (xs.drop (R.nLetters A.2)) ys (Finset.mem_range.mp hμ)
        (by rw [List.length_drop]; omega)]]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring

/-- **The facts of a distributed tree** with the types of its leaf positions: well formed, one leaf per type, the
dimensions and types of its leaves those of the positions. -/
def TreeFacts (A : DTree (DNode R) × List (Option (Fin R.letters))) : Prop :=
  DTree.WF (R.distAlphabet laws) A.1 ∧ A.1.leaves = A.2.length ∧
    DTree.leafDims (R.distAlphabet laws) 1 A.1 = A.2.map R.posDim ∧ DTree.Typed (R.distAlphabet laws) none A.1 ∧
    DTree.leafTypes (R.distAlphabet laws) none A.1 = A.2.map some

/-- **A map into a word represented in codes by a list of trees**: the facts of the trees, the letters of their
positions are those of the word, and the entry at the lines `r`, `τ` and at the letter coordinates `x` is the chain
through the trees at the letter codes of `x`. -/
def CodeRepL {u w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim u) L.K)
    (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) : Prop :=
  (∀ A ∈ As, R.TreeFacts laws A) ∧ R.wordL As = w ∧
    ∀ r x τ z, M (r, x) (τ, z) = R.partsChain laws As r.val τ.val (R.wordCodes w x)

/-- **A map represented in codes by a list of trees, or zero.** -/
def CodeRepO {u w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim u) L.K) :
    Option (List (DTree (DNode R) × List (Option (Fin R.letters)))) → Prop
  | none => M = 0
  | some As => R.CodeRepL laws M As

/-- **A tree state without grows is represented in codes by its distributed tree**, or vanishes. -/
theorem codeRepO_of_flatRep {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K)
    (o : Option (DTree (DNode R) × List (Option (Fin R.letters)))) (h : R.FlatRep laws M o) :
    R.CodeRepO laws M (optAll [o]) := by
  rcases o with _ | ⟨T, ts⟩
  · exact h.1
  · obtain ⟨hrep, -⟩ := h
    obtain ⟨s, hts, hT, hlv, hdims, hty, htys, -⟩ := id hrep
    have hn : R.nLetters ts = w.length := by rw [hts, R.nLetters_slotTypes]
    refine ⟨fun A hA => ?_, ?_, fun r x τ z => ?_⟩
    · simp only [List.mem_singleton] at hA
      subst hA
      exact ⟨hT, hlv, hdims, hty, htys⟩
    · simp only [wordL, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hts]
      exact R.filterMap_slotTypes s
    · have hz : z = () := rfl
      subst hz
      rw [← R.semA_of_rep laws M T ts hrep r τ x]
      simp only [partsChain, List.take_of_length_le (show (R.wordCodes w x).length ≤ R.nLetters ts by
        rw [R.length_wordCodes, hn]), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, τ.isLt,
        ↓reduceIte]

/-- **The entries of a juxtaposition of states with the product of their top labels**: the sum over the line between
the two parts. -/
theorem termX_tensor_entry {w w' : List (Fin R.letters)} (F : Expr R.signature [] w) (g : Expr R.signature [] w')
    (ℓF : Expr.Labels R.Perms R.readerCount F) (ℓg : Expr.Labels R.Perms R.readerCount g) (r τ : R.Reg)
    (x : WordIdx R.letterDim (w ++ w')) (z : WordIdx R.letterDim ([] ++ [])) :
    R.termX laws (Expr.tensor F g) (R.topLabel F ℓF * R.topLabel g ℓg, ℓF, ℓg) (r, x) (τ, z) =
      ∑ b, R.termX laws F ℓF (r, (appendEquiv R.letterDim w w' x).1) (b, ()) *
        R.termX laws g ℓg (b, (appendEquiv R.letterDim w w' x).2) (τ, ()) := by
  rw [R.atUnit_term_tensor laws, ite_eq_left rfl]
  exact R.tensor_col laws _ _ r x τ

/-- **The juxtaposition of states represented in codes** is represented by the concatenation of the lists of
trees. -/
theorem codeRepO_tensor {w w' : List (Fin R.letters)} (F : Expr R.signature [] w) (g : Expr R.signature [] w')
    (ℓF : Expr.Labels R.Perms R.readerCount F) (ℓg : Expr.Labels R.Perms R.readerCount g)
    {o o' : Option (List (DTree (DNode R) × List (Option (Fin R.letters))))}
    (hF : R.CodeRepO laws (R.termX laws F ℓF) o) (hg : R.CodeRepO laws (R.termX laws g ℓg) o') :
    R.CodeRepO laws (R.termX laws (Expr.tensor F g) (R.topLabel F ℓF * R.topLabel g ℓg, ℓF, ℓg))
      (o.bind fun As => o'.map (As ++ ·)) := by
  rcases o with _ | As
  · change R.termX laws (Expr.tensor F g) _ = 0
    have hF0 : R.termX laws F ℓF = 0 := hF
    ext ⟨r, x⟩ ⟨τ, z⟩
    rw [R.termX_tensor_entry laws F g ℓF ℓg r τ x z, hF0]
    simp
  rcases o' with _ | Bs
  · change R.termX laws (Expr.tensor F g) _ = 0
    have hg0 : R.termX laws g ℓg = 0 := hg
    ext ⟨r, x⟩ ⟨τ, z⟩
    rw [R.termX_tensor_entry laws F g ℓF ℓg r τ x z, hg0]
    simp
  obtain ⟨hfA, hlA, heA⟩ := hF
  obtain ⟨hfB, hlB, heB⟩ := hg
  refine ⟨fun A hA => ?_, ?_, fun r x τ z => ?_⟩
  · rcases List.mem_append.mp hA with h | h
    · exact hfA A h
    · exact hfB A h
  · rw [R.wordL_append, hlA, hlB]
  · rw [R.termX_tensor_entry laws F g ℓF ℓg r τ x z, R.wordCodes_append,
      R.partsChain_append laws As Bs _ _ _ _ r.isLt (by rw [R.length_wordCodes, ← hlA, R.length_wordL])]
    simp only [heA _ _ _ (), heB _ _ _ ()]
    exact (Fin.sum_univ_eq_sum_range (fun μ => R.partsChain laws As r.val μ _ * R.partsChain laws Bs μ τ.val _)
      R.rdim)

/-- **The juxtaposition of the identity of the empty word with a state** is the state. -/
theorem termX_idLeft {w : List (Fin R.letters)} (G : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount G) :
    R.termX laws (Expr.tensor (Expr.id []) G) (R.topLabel G ℓ, (1 : R.Perms), ℓ) = R.termX laws G ℓ := by
  ext ⟨r, x⟩ ⟨τ, z⟩
  have e := R.termX_tensor_entry laws (Expr.id []) G 1 ℓ r τ x z
  rw [show R.topLabel (Expr.id (S := R.signature) []) (1 : R.Perms) * R.topLabel G ℓ = R.topLabel G ℓ from
    one_mul _] at e
  rw [e, R.atUnit_term_id laws, ite_eq_left rfl, appendEquiv_nil_apply]
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rfl

/-! ## The complete parts before a step -/

/-- **The complete parts of an expression before its `j`-th step**, as their distributed trees: a coupon or a reader
after its step; the complete parts of the state of a composite until its layer, then the composite; the complete
parts of the right part of a juxtaposition, then those of its left part followed by its right part, then the
juxtaposition after its check. -/
def piecesT : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e → ℕ →
    List (Option (DTree (DNode R) × List (Option (Fin R.letters))))
  | _, _, .coupon k, g, j => if j = 0 then [] else [R.treeOf laws (.coupon k) g]
  | _, _, .id _, _, _ => []
  | _, _, .read a, ℓ, j => if j = 0 then [] else [R.treeOf laws (.read a) ℓ]
  | _, _, .comp s L, ℓ, j =>
      if j ≤ R.treeStepCount s then piecesT s ℓ.2.1 j else [R.treeOf laws (.comp s L) ℓ]
  | _, _, .tensor f g, ℓ, j =>
      if j < R.treeStepCount g then piecesT g ℓ.2.2 j
      else if j ≤ R.treeStepCount g + R.treeStepCount f then
        piecesT f ℓ.2.1 (j - R.treeStepCount g) ++ [R.treeOf laws g ℓ.2.2]
      else [R.treeOf laws (.tensor f g) ℓ]

open Bend

/-- **The partial tree before a step of a flat tree state is represented in codes by its complete
parts** (Lemmas 12.7, 12.8 and 15.18 and Theorem 15.20): the juxtaposition of the complete parts, or
zero when one of them vanishes. -/
theorem codeRep_treePart : ∀ {v : List (Fin R.letters)} {e : Expr R.signature [] v}, IsFlatTreeState e →
    ∀ j ≤ R.treeStepCount e, ∀ ℓ : Expr.Labels R.Perms R.readerCount e,
      R.CodeRepO laws (R.termX laws (R.treePart e j).P ((R.treePart e j).lab ℓ)) (optAll (R.piecesT laws e ℓ j)) := by
  intro v e he
  induction he with
  | state k h =>
    intro j hj ℓ
    rw [R.treeStepCount_cast h] at hj
    change j ≤ 1 at hj
    rcases Nat.lt_or_ge j 1 with h0 | h1
    · have hj0 : j = 0 := by omega
      subst hj0
      have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u') (_ : u' = [])
          (ℓ : Expr.Labels R.Perms R.readerCount
            (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k))),
          R.CodeRepO laws (R.termX laws (R.treePart (hu ▸ Expr.coupon k) 0).P
            ((R.treePart (hu ▸ Expr.coupon k) 0).lab ℓ)) (optAll (R.piecesT laws (hu ▸ Expr.coupon k) ℓ 0)) := by
        intro u' hu hu0 ℓ
        subst hu
        have hsub : Subsingleton (WordIdx R.letterDim (R.signature.input k)) := by
          rw [hu0]
          exact inferInstanceAs (Subsingleton Unit)
        change R.CodeRepL laws (R.termX laws (Expr.id (R.signature.input k)) 1) []
        refine ⟨fun A hA => absurd hA List.not_mem_nil, by simp [wordL, hu0], fun r x τ z => ?_⟩
        rw [R.atUnit_term_id laws, ite_eq_left rfl, Subsingleton.elim z x]
        simp only [Matrix.one_apply, Prod.mk.injEq, and_true, partsChain, Fin.val_inj]
      exact key h rfl ℓ
    · have hj1 : j = 1 := by omega
      subst hj1
      have hcount : R.treePart (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k)) 1 =
          ⟨_, h ▸ Expr.coupon k, id⟩ := by
        have := R.treePart_count (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k))
        rwa [R.treeStepCount_cast] at this
      have hpieces : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u')
          (ℓ : Expr.Labels R.Perms R.readerCount
            (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k))),
          R.piecesT laws (hu ▸ Expr.coupon k) ℓ 1 = [R.treeOf laws (hu ▸ Expr.coupon k) ℓ] := by
        intro u' hu ℓ
        subst hu
        rfl
      rw [hcount, hpieces h ℓ]
      exact R.codeRepO_of_flatRep laws _ _ (R.treeOf_rep_flat laws (IsFlatTreeState.state k h) ℓ)
  | @insert l r s k h hs ih =>
    intro j hj ℓ
    change j ≤ R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s + 1) with hlt | hge
    · rw [R.treePart_comp_of_le s _ (by omega)]
      have hp : R.piecesT laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
          (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k))) (Expr.id r))) ℓ j =
          R.piecesT laws s ℓ.2.1 j := by
        simp only [piecesT, show j ≤ R.treeStepCount s by omega, ↓reduceIte]
      rw [hp]
      exact ih j (by omega) ℓ.2.1
    · have hj' : j = R.treeStepCount s + 1 := by omega
      subst hj'
      rw [R.treePart_comp_succ]
      have hp : R.piecesT laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
          (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k))) (Expr.id r))) ℓ
          (R.treeStepCount s + 1) = [R.treeOf laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
          (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k))) (Expr.id r))) ℓ] := by
        simp only [piecesT, show ¬ R.treeStepCount s + 1 ≤ R.treeStepCount s by omega, ↓reduceIte]
      rw [hp]
      exact R.codeRepO_of_flatRep laws _ _ (R.treeOf_rep_flat laws (IsFlatTreeState.insert s k h hs) ℓ)
  | @read l r a s hs ih =>
    intro j hj ℓ
    change j ≤ R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s + 1) with hlt | hge
    · rw [R.treePart_comp_of_le s _ (by omega)]
      have hp : R.piecesT laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))
          ℓ j = R.piecesT laws s ℓ.2.1 j := by
        simp only [piecesT, show j ≤ R.treeStepCount s by omega, ↓reduceIte]
      rw [hp]
      exact ih j (by omega) ℓ.2.1
    · have hj' : j = R.treeStepCount s + 1 := by omega
      subst hj'
      rw [R.treePart_comp_succ]
      have hp : R.piecesT laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))
          ℓ (R.treeStepCount s + 1) = [R.treeOf laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
            (Expr.read a)) (Expr.id r))) ℓ] := by
        simp only [piecesT, show ¬ R.treeStepCount s + 1 ≤ R.treeStepCount s by omega, ↓reduceIte]
      rw [hp]
      exact R.codeRepO_of_flatRep laws _ _ (R.treeOf_rep_flat laws (IsFlatTreeState.read s hs) ℓ)
  | juxtapose s s' hs hs' ih ih' =>
    intro j hj ℓ
    change j ≤ R.treeStepCount s' + R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s') with h1 | h1
    · rw [R.treePart_tensor_of_lt s s' h1]
      have hp : R.piecesT laws (Expr.tensor s s') ℓ j = R.piecesT laws s' ℓ.2.2 j := by
        simp only [piecesT, h1, ↓reduceIte]
      rw [hp]
      change R.CodeRepO laws (R.termX laws (Expr.tensor (Expr.id []) (R.treePart s' j).P)
        (R.topLabel (R.treePart s' j).P ((R.treePart s' j).lab ℓ.2.2), (1 : R.Perms),
          (R.treePart s' j).lab ℓ.2.2)) _
      rw [R.termX_idLeft laws]
      exact ih' j h1.le ℓ.2.2
    · rcases Nat.lt_or_ge (R.treeStepCount s' + R.treeStepCount s) j with h2 | h2
      · have hj' : j = R.treeStepCount s' + R.treeStepCount s + 1 := by omega
        subst hj'
        rw [R.treePart_tensor_succ]
        have hp : R.piecesT laws (Expr.tensor s s') ℓ (R.treeStepCount s' + R.treeStepCount s + 1) =
            [R.treeOf laws (Expr.tensor s s') ℓ] := by
          simp only [piecesT, show ¬ R.treeStepCount s' + R.treeStepCount s + 1 < R.treeStepCount s' by omega,
            show ¬ R.treeStepCount s' + R.treeStepCount s + 1 ≤ R.treeStepCount s' + R.treeStepCount s by omega,
            ↓reduceIte]
        rw [hp]
        exact R.codeRepO_of_flatRep laws _ _ (R.treeOf_rep_flat laws (IsFlatTreeState.juxtapose s s' hs hs') ℓ)
      · rw [R.treePart_tensor_of_le s s' h1 h2]
        have hp : R.piecesT laws (Expr.tensor s s') ℓ j =
            R.piecesT laws s ℓ.2.1 (j - R.treeStepCount s') ++ [R.treeOf laws s' ℓ.2.2] := by
          simp only [piecesT, show ¬ j < R.treeStepCount s' by omega, h2, ↓reduceIte]
        rw [hp, optAll_append]
        exact R.codeRepO_tensor laws _ s' _ ℓ.2.2 (ih (j - R.treeStepCount s') (by omega) ℓ.2.1)
          (R.codeRepO_of_flatRep laws _ _ (R.treeOf_rep_flat laws hs' ℓ.2.2))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
