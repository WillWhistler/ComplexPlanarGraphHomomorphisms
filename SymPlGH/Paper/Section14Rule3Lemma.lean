module

public import SymPlGH.Paper.Section14DiscRule3
public import SymPlGH.Paper.Section14Rule1Lemma
public import SymPlGH.Paper.Section14WrapRule

/-!
# Lemma 14.52 (Rule 3: bends) in its printed form

The three constructions of Rule 3 at the labels that the tuple gives them: the lists at the new nodes are the products
of the lists below them (`pairingLabels`, `bendFrontLabels`), and the projections of the front of the smaller disc are
inserted at the numbers of its letters (`readsL`). The numbers of the front are typed selections; the two legs of a
letter carry the same number where they belong to one run.

* `readsL`: **the readers at the numbers of a front**, consistent, with the positions of the numbers;
* `letterConsts`: **the finite list** of the constants of the cups and caps of the letters, at their pair words, the
  numbers of their legs and the summands at which they stand;
* `lemma_14_52`: **Lemma 14.52** with every printed clause: the value `κ` of the disc of a bend at every station and
  `κ ≠ 0`, the pairing `val_Δ(z, ω) = κ' val_Δ'(z, ω)` and the bent wire `val_Δ(z, ω) = κ' val_Δ'(z, ω'')` with
  `κ' ≠ 0`, the scalars products of constants from the finite list, one for each letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)

/-! ## The readers at the numbers of a front -/

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {act : H → R.Perms → R.Perms}

/-- **The readers at the numbers of a front**: the projection of the number of every letter, the list `1` at every
node. -/
def readsL {G : Type} [One G] : (w : List (Fin n)) → (tw : TSel readers) → TSel.letters tw = w →
    Expr.Labels G readers (readsOn (S := S) w)
  | [], _, _ => (1 : G)
  | a :: w, x :: tw, h =>
      have h' : x.1 :: TSel.letters tw = a :: w := h
      ((1 : G), ((1 : G), Fin.cast (congrArg readers (List.cons.inj h').1) x.2),
        readsL w tw (List.cons.inj h').2)
  | _ :: _, [], h => absurd h (by simp [TSel.letters])

theorem top_readsL {G : Type} [One G] : ∀ (w : List (Fin n)) (tw : TSel readers) (h : TSel.letters tw = w),
    Expr.top (readsOn (S := S) w) (readsL (G := G) w tw h) = 1
  | [], _, _ => rfl
  | _ :: _, _ :: _, _ => rfl
  | _ :: _, [], h => absurd h (by simp [TSel.letters])

/-- **The readers at the numbers of a front are consistent.** -/
theorem lcn_readsL (hA : TwistLaws R A act) : ∀ (ρ : H) (w : List (Fin n)) (tw : TSel readers)
    (h : TSel.letters tw = w),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn (S := S) w)
      (readsL (G := R.Perms) w tw h)
  | _, [], _, _ => rfl
  | ρ, a :: w, x :: tw, h => by
      have h' : x.1 :: TSel.letters tw = a :: w := h
      change R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.tensor (Expr.read (S := S) a) (readsOn w))
        ((1 : R.Perms), ((1 : R.Perms), Fin.cast (congrArg readers (List.cons.inj h').1) x.2),
          readsL w tw (List.cons.inj h').2)
      refine ⟨rfl, lcn_readsL hA ρ w tw (List.cons.inj h').2, ?_⟩
      change (1 : R.Perms) = 1 * act _ (Expr.top (readsOn (S := S) w) (readsL (G := R.Perms) w tw (List.cons.inj h').2))
      rw [top_readsL, RecordDatum.act_one_right laws hA, mul_one]
  | _, _ :: _, [], h => absurd h (by simp [TSel.letters])

/-- **The positions of the readers at the numbers of a front are the numbers.** -/
theorem readsPosL_readsL : ∀ (w : List (Fin n)) (tw : TSel readers) (h : TSel.letters tw = w),
    LiftedLetters.readsPosL (R := R) (S := S) readers w (readsL w tw h) = TSel.pos tw
  | [], tw, h => by
      have : tw = [] := List.map_eq_nil_iff.mp h
      subst this
      funext k
      simp [LiftedLetters.readsPosL, TSel.pos]
  | a :: w, x :: tw, h => by
      have h' : x.1 :: TSel.letters tw = a :: w := h
      funext k
      cases k with
      | zero => simp [LiftedLetters.readsPosL, readsL, TSel.pos]
      | succ k =>
          have ih := congrFun (readsPosL_readsL w tw (List.cons.inj h').2) k
          change LiftedLetters.readsPosL (R := R) (S := S) readers w (readsL w tw (List.cons.inj h').2) k = _
          rw [ih]
          simp [TSel.pos]
  | _ :: _, [], h => absurd h (by simp [TSel.letters])

end Reads

/-! ## The finite list of the constants of the letters -/

section Consts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A)

/-- **The constants of the letters**: the constants of the cup and of the cap of a letter `a` at a lift, at the numbers
`s` of its two legs and the summand `c` at which it stands. -/
def letterConsts : Set L.K :=
  {z | ∃ (a : Fin n) (l : H) (s : SelWord R) (c : Fin M.blocks),
    s.letters = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] l) ∧
      (z = letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] l)) s c ∨
        z = letterCapConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] l)) s c)}

omit [Group H] in
/-- The selected words with a given word of letters form a finite set. -/
theorem finite_selOf (w : List (Fin R.letters)) : Finite {s : SelWord R // s.letters = w} := by
  have hfin := (List.finite_length_eq (Σ a : Fin R.letters, Fin (R.readerCount a)) w.length).to_subtype
  refine Finite.of_injective (β := {l : List (Σ a : Fin R.letters, Fin (R.readerCount a)) | l.length = w.length})
    (fun s => ⟨s.1, by
      have h := congrArg List.length s.2
      simpa [SelWord.letters] using h⟩) ?_
  intro a b h
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

/-- **The constants of the letters form a finite list.** -/
theorem letterConsts_finite [Finite H] : (letterConsts ML K).Finite := by
  let D := Σ p : Fin n × H × Fin M.blocks,
    {s : SelWord R // s.letters = T.word [K.dual p.1, p.1] (leftLift T.σ [K.dual p.1, p.1] p.2.1)}
  have : Finite D := by
    have := fun p : Fin n × H × Fin M.blocks =>
      finite_selOf (R := R) (T.word [K.dual p.1, p.1] (leftLift T.σ [K.dual p.1, p.1] p.2.1))
    exact inferInstanceAs (Finite (Σ p : Fin n × H × Fin M.blocks, _))
  let f₁ : D → L.K := fun d =>
    letterCupConst ML (T.word [K.dual d.1.1, d.1.1] (leftLift T.σ [K.dual d.1.1, d.1.1] d.1.2.1)) d.2.1 d.1.2.2
  let f₂ : D → L.K := fun d =>
    letterCapConst ML (T.word [K.dual d.1.1, d.1.1] (leftLift T.σ [K.dual d.1.1, d.1.1] d.1.2.1)) d.2.1 d.1.2.2
  refine ((Set.finite_range f₁).union (Set.finite_range f₂)).subset ?_
  rintro z ⟨a, l, s, c, hs, hz | hz⟩
  · exact Or.inl ⟨⟨(a, l, c), ⟨s, hs⟩⟩, hz.symm⟩
  · exact Or.inr ⟨⟨(a, l, c), ⟨s, hs⟩⟩, hz.symm⟩

end Consts

/-! ## The three constructions at the labels of the tuple -/

section Printed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (W : WordLines M) {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (act : H → R.Perms → R.Perms)

/-- **The two legs of every letter of a bend word carry the same number**, letter by letter from the outside in, at
the summands at which the letters stand. -/
def LegsAgree (ρ : H) (U : List (Fin n)) (sv : SelWord R) (c : Fin M.blocks) : Prop :=
  ∀ x ∈ bendFactors K ρ U sv c, TurnDiag 1 (R.posOf x.2.1)

omit [Group H] in
theorem tsel_letters_append (tw tw' : TSel readers) :
    TSel.letters (tw ++ tw') = TSel.letters tw ++ TSel.letters tw' := List.map_append ..

/-- **The labels of a pairing** of the parts `Y Y^∨` of the front of `Δ'`, at the numbers `tw` of that front: the
projections of the numbers, the list `1` at the pairing, and at the two new composites the products of the lists
below them. -/
def pairingLabels (ρ : H) {p L₀ R₀ : List (Fin n)} (U : List (Fin n)) (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀)))
    (μ' : Expr.Labels R.Perms readers D') (tw : TSel readers) (htw : TSel.letters tw = L₀ ++ (bendWord K U ++ R₀)) :
    Expr.Labels R.Perms readers (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U))) :=
  (Expr.top (pairingE K L₀ R₀ U) (pairingEL (readers := readers) K L₀ R₀ U) *
      act (nodeTwist T.σ (L₀ ++ (bendWord K U ++ R₀)) (L₀ ++ ([] ++ R₀)) ρ)
        (Expr.top (readsOn (S := S) _) (readsL (G := R.Perms) _ tw htw)) *
      act (nodeTwist T.σ (L₀ ++ (bendWord K U ++ R₀)) (L₀ ++ ([] ++ R₀)) ρ) (Expr.top D' μ'),
    μ', (Expr.top (pairingE K L₀ R₀ U) (pairingEL (readers := readers) K L₀ R₀ U) *
      act (nodeTwist T.σ (L₀ ++ (bendWord K U ++ R₀)) (L₀ ++ ([] ++ R₀)) ρ)
        (Expr.top (readsOn (S := S) _) (readsL (G := R.Perms) _ tw htw)),
      readsL _ tw htw, pairingEL K L₀ R₀ U))

/-- The number of a letter at a lift, a slot of its typed letter. -/
abbrev slotAt (l : H) (a : Fin n) (i : Fin (readers a)) : Σ b : Fin R.letters, Fin (R.readerCount b) :=
  ⟨T.lo l a, finCongr (hreaders l a).symm i⟩

/-- **The labels of a wire of the port of `Δ'` bent into the front**, the numbers `i'`, `i` of its two legs: the
projections of the numbers of the legs, the list `1` at the cup and its identities, and at the new nodes the products
of the lists below them. -/
def bendFrontLabels (ρ : H) {p v' : List (Fin n)} (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v')
    (μ' : Expr.Labels R.Perms readers D') (i' : Fin (readers (K.dual a))) (i : Fin (readers a)) :
    Expr.Labels R.Perms readers (bendFrontE K a D') :=
  bendFrontEL K a D' μ' (readsL (G := R.Perms) [K.dual a, a] [⟨K.dual a, i'⟩, ⟨a, i⟩] rfl)
    (Expr.top (castIn (List.append_assoc p [K.dual a] [a]) (Expr.tensor D' (Expr.id [a])))
      (castInL (List.append_assoc p [K.dual a] [a]) (Expr.tensor D' (Expr.id [a]))
        (Expr.top D' μ' * act (nodeTwist T.σ (p ++ [K.dual a]) v' (leftLift T.σ [a] ρ)) (1 : R.Perms), μ',
          (1 : R.Perms))) *
      act (nodeTwist T.σ (p ++ [K.dual a, a]) (v' ++ [a]) ρ) (1 : R.Perms))
    (Expr.top D' μ' * act (nodeTwist T.σ (p ++ [K.dual a]) v' (leftLift T.σ [a] ρ)) (1 : R.Perms))

variable {act}

omit ML W hreaders in
/-- The pairing between identities is consistent at its labels. -/
theorem lcn_pairingE (hA : TwistLaws R A act) (ρ : H) (L₀ R₀ U : List (Fin n)) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (pairingE K L₀ R₀ U)
      (pairingEL K L₀ R₀ U) := by
  have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  refine ⟨rfl, ⟨lcn_stringCap K hA U _, rfl, ?_⟩, ?_⟩
  · change (1 : R.Perms) = Expr.top (stringCap K U) (stringCapL K U) * act _ 1
    rw [top_stringCapL, hact, mul_one]
  · change (1 : R.Perms) = 1 * act _ 1
    rw [hact, mul_one]

omit ML W hreaders in
theorem top_castInL {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Expr.top (castIn h e) (castInL h e ℓ) = Expr.top e ℓ := by
  subst h
  rfl

/-- **The clauses of Lemma 14.52**: the finite list of the constants of the letters; the disc of a bend with its
value `κ` at every station, `κ` the product of the constants of its letters and `κ ≠ 0` where the two legs of every
letter carry the same number; the pairing with its scalar `κ'`; and the wire of the port bent into the front with its
scalar `κ'`, at the numbers of the fronts (strings of numbered letters). -/
abbrev Rule3Clauses (act : H → R.Perms → R.Perms) : Prop :=
  (letterConsts ML K).Finite ∧
  (∀ (ρ : H) (U : List (Fin n)) (tw : TSel readers) (htw : TSel.letters tw = bendWord K U),
    (∀ a ∈ bendWord K U, ∀ l, M.isLine (T.lo l a)) → ∀ c : Fin M.blocks,
    stationRow ML T mat A readers hreaders ρ (stringCup K U) (stringCupL K U) tw htw c =
        cupConst ML K hreaders ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c •
          ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ)))
            (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ))) L.K) [] rfl c ∧
      cupConst ML K hreaders ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c =
        ((bendFactors K ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c).map
          fun x => letterCupConst ML x.1 x.2.1 x.2.2).prod ∧
      (∀ x ∈ bendFactors K ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c,
        letterCupConst ML x.1 x.2.1 x.2.2 ∈ letterConsts ML K) ∧
      (LegsAgree K ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c →
        cupConst ML K hreaders ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c ≠ 0)) ∧
  (∀ (ρ : H) {p L₀ R₀ : List (Fin n)} (U : List (Fin n)) (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀)))
    (μ' : Expr.Labels R.Perms readers D') (tw₁ twg tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = L₀)
    (hg : TSel.letters twg = bendWord K U) (h₃ : TSel.letters tw₃ = R₀),
    (∀ a ∈ L₀ ++ (bendWord K U ++ R₀), ∀ l, M.isLine (T.lo l a)) → ∀ c : Fin M.blocks,
    stationRow ML T mat A readers hreaders ρ (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U)))
        (pairingLabels K act ρ U D' μ' (tw₁ ++ (twg ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]))
        (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) •
        stationRow ML T mat A readers hreaders ρ D' μ' (tw₁ ++ (twg ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ∧
    capConst ML K hreaders (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) =
      ((bendFactors K (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c)).map
          fun x => letterCapConst ML x.1 x.2.1 x.2.2).prod ∧
    (∀ x ∈ bendFactors K (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c),
      letterCapConst ML x.1 x.2.1 x.2.2 ∈ letterConsts ML K) ∧
    (LegsAgree K (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) →
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) ≠ 0)) ∧
  (∀ (ρ : H) {p v' : List (Fin n)} (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v')
    (μ' : Expr.Labels R.Perms readers D') (tw' : TSel readers) (htw' : TSel.letters tw' = v')
    (i : Fin (readers a)) (i' : Fin (readers (K.dual a))),
    (∀ x ∈ v' ++ [a], ∀ l, M.isLine (T.lo l x)) → (∀ l, M.isLine (T.lo l (K.dual a))) →
    ∀ (c c'' : Fin M.blocks), M.leftOf [slotAt hreaders (leftLift T.σ [a] ρ) a i] c = some c'' →
    (i'.val = i.val →
      M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) ∧
    (∀ (sp : SelWord R) (esp : sp.letters = T.word p (leftLift T.σ (p ++ []) ρ * 1))
      (esp' : sp.letters = T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)))
      (b : Fin M.blocks) (ι : M.MIdx sp b c) (j : Fin (M.size b)) (o : M.UnitIdx)
      (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' =
        some c),
      stationRow ML T mat A readers hreaders ρ (bendFrontE K a D') (bendFrontLabels K act ρ a D' μ' i' i)
          (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c
          ⟨T.word p (leftLift T.σ (p ++ []) ρ * 1) ++ T.word [] (leftLift T.σ [] ρ * 1),
            M.basisOfPair ⟨⟨sp, esp⟩, ⟨[], rfl⟩, b, c, c, ι, ⟨rfl⟩, j, ⟨0, hsize c⟩⟩⟩ o ⟨c, ⟨0, hsize c⟩⟩ =
        letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
            [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
              slotAt hreaders (leftLift T.σ [a] ρ) a i] c *
          stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c''
            ⟨T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) ++
                T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)),
              M.basisOfPair ⟨⟨sp, esp'⟩, ⟨[slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))
                (K.dual a) i'], rfl⟩, b, c, c'', ι, M.lineIdx _ c c'' ht', j, ⟨0, hsize c''⟩⟩⟩
            o ⟨c'', ⟨0, hsize c''⟩⟩) ∧
    (i'.val = i.val →
      letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
          slotAt hreaders (leftLift T.σ [a] ρ) a i] c ≠ 0) ∧
    letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
          slotAt hreaders (leftLift T.σ [a] ρ) a i] c ∈ letterConsts ML K)

variable (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
include hA hT

omit W hT in
/-- **Rule 3 for the disc of a bend, at the numbers of its front.** -/
theorem rule3_bend_station (ρ : H) (U : List (Fin n)) (tw : TSel readers) (htw : TSel.letters tw = bendWord K U)
    (hfront : ∀ a ∈ bendWord K U, ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (stringCup K U) (stringCupL K U) tw htw c =
      cupConst ML K hreaders ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c •
        ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ)))
          (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ))) L.K) [] rfl c := by
  unfold stationRow
  rw [mrow_typedVal_lin (mul_one (leftLift T.σ [] ρ))]
  exact rule3_bend ML K hreaders hA ρ U _ _ (selWord_isLine _ _ fun a ha l => hfront a (htw ▸ ha) l) c

omit W in
/-- **Rule 3 for a pairing, at the numbers of the front**: at the labels that the tuple gives the pairing,
`val_Δ(z, c) = κ' · val_Δ'(z, c)` at every station, whatever the labels of `Δ'`. -/
theorem rule3_pairing_station (ρ : H) {p L₀ R₀ : List (Fin n)} (U : List (Fin n))
    (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀))) (μ' : Expr.Labels R.Perms readers D') (tw₁ twg tw₃ : TSel readers)
    (h₁ : TSel.letters tw₁ = L₀) (hg : TSel.letters twg = bendWord K U) (h₃ : TSel.letters tw₃ = R₀)
    (hfront : ∀ a ∈ L₀ ++ (bendWord K U ++ R₀), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U)))
        (pairingLabels K act ρ U D' μ' (tw₁ ++ (twg ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]))
        (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) •
        stationRow ML T mat A readers hreaders ρ D' μ' (tw₁ ++ (twg ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c := by
  have htw : TSel.letters (tw₁ ++ (twg ++ tw₃)) = L₀ ++ (bendWord K U ++ R₀) := by
    rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]
  by_cases hD : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ D' μ'
  · have hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U))) (pairingLabels K act ρ U D' μ' _ htw) :=
      ⟨hD, ⟨lcn_readsL hA ρ _ _ htw, lcn_pairingE K hA ρ L₀ R₀ U, rfl⟩, rfl⟩
    have hpw : wordPerm T.σ (bendWord K U) = 1 := wordPerm_bendWord K U
    have hB : leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ) = leftLift T.σ R₀ ρ := by
      simp only [leftLift, hpw, inv_one, one_mul]
    set s₁ := T.selWord readers hreaders tw₁ (leftLift T.σ L₀ (leftLift T.σ ([] ++ R₀) ρ)) with hs₁
    set sg := T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)) with hsg
    set s₃ := T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ) with hs₃
    have e₁ : s₁.letters = T.word L₀ (leftLift T.σ L₀ (leftLift T.σ ([] ++ R₀) ρ)) :=
      T.letters_selWord readers hreaders _ _ h₁
    have eg : sg.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)) :=
      T.letters_selWord readers hreaders _ _ hg
    have e₃ : s₃.letters = T.word R₀ (leftLift T.σ R₀ ρ) := T.letters_selWord readers hreaders _ _ h₃
    have hsel_out : T.selWord readers hreaders (tw₁ ++ tw₃) (leftLift T.σ (L₀ ++ ([] ++ R₀)) ρ) = s₁ ++ ([] ++ s₃) := by
      rw [leftLift_append]
      exact T.selWord_append readers hreaders _ _ _ _ (by rw [h₁, wordPerm_mul_leftLift]; rfl)
    have hsel_g3 : T.selWord readers hreaders (twg ++ tw₃) (leftLift T.σ (bendWord K U ++ R₀) ρ) = sg ++ s₃ := by
      rw [leftLift_append]
      exact T.selWord_append readers hreaders _ _ _ _ (by rw [hg, wordPerm_mul_leftLift])
    have hsel_in : T.selWord readers hreaders (tw₁ ++ (twg ++ tw₃)) (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ) =
        s₁ ++ (sg ++ s₃) := by
      rw [← hsel_g3, leftLift_append]
      refine T.selWord_append readers hreaders _ _ _ _ (by rw [h₁, wordPerm_mul_leftLift]) |>.trans ?_
      congr 2
      rw [leftLift_append T.σ (bendWord K U) R₀ ρ, hB]
      rfl
    have eout : (s₁ ++ ([] ++ s₃)).letters = T.word (L₀ ++ ([] ++ R₀)) (leftLift T.σ (L₀ ++ ([] ++ R₀)) ρ) := by
      rw [← hsel_out]
      exact T.letters_selWord readers hreaders _ _ (by rw [tsel_letters_append, h₁, h₃]; rfl)
    have ein : (s₁ ++ (sg ++ s₃)).letters =
        T.word (L₀ ++ (bendWord K U ++ R₀)) (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ) := by
      rw [← hsel_in]
      exact T.letters_selWord readers hreaders _ _ htw
    have hpos : R.Agree (T.word (L₀ ++ (bendWord K U ++ R₀)) (leftLift T.σ (L₀ ++ (bendWord K U ++ R₀)) ρ))
        (LiftedLetters.readsPosL (S := S) readers _ (readsL (G := R.Perms) (S := S) _ _ htw)) (R.posOf (s₁ ++ (sg ++ s₃))) := by
      rw [← hsel_in, LiftedLetters.posOf_selWord, readsPosL_readsL]
      exact fun _ _ => rfl
    have hl : ∀ y ∈ s₁ ++ (sg ++ s₃), M.isLine y.1 := by
      rw [← hsel_in]
      exact selWord_isLine _ _ fun a ha l => hfront a (htw ▸ ha) l
    have hl₁ : ∀ y ∈ s₁, M.isLine y.1 := fun y hy => hl y (List.mem_append_left _ hy)
    have hlg : ∀ y ∈ sg, M.isLine y.1 := fun y hy => hl y (List.mem_append_right _ (List.mem_append_left _ hy))
    have hl₃ : ∀ y ∈ s₃, M.isLine y.1 := fun y hy => hl y (List.mem_append_right _ (List.mem_append_right _ hy))
    unfold stationRow
    rw [mrow_typedVal_lin (mul_one (leftLift T.σ p ρ)), mrow_typedVal_lin (mul_one (leftLift T.σ p ρ)),
      ML.mrow_congr_sel _ hsel_out _ eout, ML.mrow_congr_sel _ hsel_in _ ein]
    exact rule3_pairing_all ML K hreaders hA hT ρ U D' μ' _ _ _ hc s₁ sg s₃ e₁ eg e₃ ein eout hpos hl₁ hlg hl₃ c
  · have h0 : stationRow ML T mat A readers hreaders ρ D' μ' (tw₁ ++ (twg ++ tw₃)) htw c = 0 :=
      stationRow_eq_zero_of_not_consistent hA hT ρ D' μ' _ htw c hD
    rw [h0, smul_zero]
    exact stationRow_eq_zero_of_not_consistent hA hT ρ _ _ _ _ c (fun hc => hD hc.1)

omit W in
/-- **Rule 3 for a wire of the port bent into the front, at the numbers of the front**: the last wire `a^∨` of the
port of `Δ'` is bent into the front, its two legs with the numbers `i'` and `i`, the bent leg `a` at the right end of
the front. At the labels that the tuple gives the new nodes, at the station `c` and the station `c''` that the
matching of the bent letter gives, `val_Δ(z, c) = κ' · val_Δ'(z, c'')` (entry by entry, the line `sp` of the port
followed by the line of the bent leg on the right), whatever the labels of `Δ'`. Where the two legs carry the same
number the matching of `a^∨` returns `c''` to `c`, `κ' ≠ 0`, and `κ'` is a constant of the list `letterConsts`. -/
theorem rule3_bendFront_station (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a))
    (hCV : ∀ Y, M.CupVecRows [Y]) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a)
    (ρ : H) {p v' : List (Fin n)} (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v')
    (μ' : Expr.Labels R.Perms readers D') (tw' : TSel readers) (htw' : TSel.letters tw' = v')
    (i : Fin (readers a)) (i' : Fin (readers (K.dual a)))
    (hfront : ∀ x ∈ v' ++ [a], ∀ l, M.isLine (T.lo l x)) (hdl : ∀ l, M.isLine (T.lo l (K.dual a)))
    (c c'' : Fin M.blocks) (hc'' : M.leftOf [slotAt hreaders (leftLift T.σ [a] ρ) a i] c = some c'') :
    (i'.val = i.val →
      M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) ∧
    (∀ (sp : SelWord R) (esp : sp.letters = T.word p (leftLift T.σ (p ++ []) ρ * 1))
      (esp' : sp.letters = T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)))
      (b : Fin M.blocks) (ι : M.MIdx sp b c) (j : Fin (M.size b)) (o : M.UnitIdx)
      (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c),
      stationRow ML T mat A readers hreaders ρ (bendFrontE K a D') (bendFrontLabels K act ρ a D' μ' i' i)
          (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c
          ⟨T.word p (leftLift T.σ (p ++ []) ρ * 1) ++ T.word [] (leftLift T.σ [] ρ * 1),
            M.basisOfPair ⟨⟨sp, esp⟩, ⟨[], rfl⟩, b, c, c, ι, ⟨rfl⟩, j, ⟨0, hsize c⟩⟩⟩ o ⟨c, ⟨0, hsize c⟩⟩ =
        letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
            [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
              slotAt hreaders (leftLift T.σ [a] ρ) a i] c *
          stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c''
            ⟨T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) ++
                T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)),
              M.basisOfPair ⟨⟨sp, esp'⟩, ⟨[slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'],
                rfl⟩, b, c, c'', ι, M.lineIdx _ c c'' ht', j, ⟨0, hsize c''⟩⟩⟩
            o ⟨c'', ⟨0, hsize c''⟩⟩) ∧
    (i'.val = i.val →
      letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
          slotAt hreaders (leftLift T.σ [a] ρ) a i] c ≠ 0) ∧
    letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
          slotAt hreaders (leftLift T.σ [a] ρ) a i] c ∈ letterConsts ML K := by
  set t := slotAt hreaders (leftLift T.σ [a] ρ) a i with ht
  set t' := slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i' with ht'def
  have ep : SelWord.letters [t', t] = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) := by
    rw [show [K.dual a, a] = [K.dual a] ++ [a] from rfl, T.word_tensorOut]
    rfl
  have hlt : M.isLine t.1 := hfront a (List.mem_append_right _ (List.mem_singleton_self a)) _
  have hlt' : M.isLine t'.1 := hdl _
  have hl2 : ∀ y ∈ [t', t], M.isLine y.1 := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hlt'
    · exact hlt
  have hsome : (M.leftOf ([t', t].drop 1) c).isSome := by
    change (M.leftOf [t] c).isSome
    rw [hc'']
    rfl
  have hdiag : i'.val = i.val → TurnDiag 1 (R.posOf [t', t]) := by
    intro hii k hk
    obtain rfl : k = 0 := by omega
    simpa [RecordDatum.posOf, t, t', slotAt] using hii
  have hne : i'.val = i.val → letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)) [t', t] c ≠ 0 :=
    fun hii => (letterCupConst_ne_zero_iff_diag ML K (hreaders := hreaders) hA hdual hDL hdd ρ a (hCV _) [t', t] ep
      hl2 c).mpr ⟨hdiag hii, hsome⟩
  refine ⟨fun hii => ?_, fun sp esp esp' b ι j o ht'' => ?_, hne, ⟨a, ρ, [t', t], c, ep, Or.inl rfl⟩⟩
  · -- the matching of the dual leg returns `c''` to `c`
    have h := hne hii
    unfold letterCupConst at h
    by_cases hp : M.leftOf [t', t] c = some c
    · have e : M.leftOf [t', t] c = M.leftOf ([t'] ++ [t]) c := rfl
      rw [e, MoritaLines.leftOf_append, hc''] at hp
      exact hp
    · exact absurd (by simp [ep, hp]) h
  · -- the value formula
    set sv := T.selWord readers hreaders tw' (leftLift T.σ v' (leftLift T.σ [a] ρ)) with hsv
    have ev : sv.letters = T.word v' (leftLift T.σ v' (leftLift T.σ [a] ρ)) :=
      T.letters_selWord readers hreaders _ _ htw'
    have hsel : T.selWord readers hreaders (tw' ++ [⟨a, i⟩]) (leftLift T.σ (v' ++ [a]) ρ) = sv ++ [t] := by
      rw [leftLift_append]
      exact T.selWord_append readers hreaders _ _ _ _ (by rw [htw', wordPerm_mul_leftLift])
    have ev' : (sv ++ [t]).letters = T.word (v' ++ [a]) (leftLift T.σ (v' ++ [a]) ρ) := by
      rw [← hsel]
      exact T.letters_selWord readers hreaders _ _ (by rw [tsel_letters_append, htw']; rfl)
    have hl : ∀ y ∈ sv, M.isLine y.1 :=
      selWord_isLine _ _ fun x hx l => hfront x (List.mem_append_left _ (htw' ▸ hx)) l
    have hpos : R.Agree (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        (LiftedLetters.readsPosL (S := S) readers [K.dual a, a]
          (readsL (G := R.Perms) (S := S) [K.dual a, a] [⟨K.dual a, i'⟩, ⟨a, i⟩] rfl)) (R.posOf [t', t]) := by
      rw [readsPosL_readsL]
      intro k hk
      rw [T.length_word] at hk
      rcases k with _ | _ | k
      · rfl
      · rfl
      · simp at hk
    by_cases hD : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [a] ρ) D' μ'
    · have hact : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
      have hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bendFrontE K a D')
          (bendFrontLabels K act ρ a D' μ' i' i) := by
        refine ⟨⟨rfl, ⟨lcn_cupE K ρ a, lcn_readsL hA ρ _ _ _, ?_⟩, ?_⟩,
          (lcn_castIn _ _ _ ρ).mpr ⟨hD, rfl, rfl⟩, rfl⟩
        · change (1 : R.Perms) = Expr.top (readsOn (S := S) [K.dual a, a])
            (readsL (G := R.Perms) (S := S) [K.dual a, a] [⟨K.dual a, i'⟩, ⟨a, i⟩] rfl) *
              act _ (Expr.top (K.cupE a) (cupEL (readers := readers) K a))
          rw [top_readsL, show Expr.top (K.cupE a) (cupEL (readers := readers) K a) = 1 from
            Expr.top_couponCastLabel _ _ _ _, hact, mul_one]
        · change (1 : R.Perms) = 1 * act _ 1
          rw [hact, mul_one]
      unfold stationRow
      rw [ML.mrow_congr_sel _ hsel _ ev', mrow_typedVal_lin (mul_one (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)))]
      exact rule3_bendFront ML K hreaders hA hT ρ a D' μ' _ _ _ hc sv t t' ev rfl ev' ep rfl hpos hl hlt hlt' sp esp
        esp' b c c'' ι j o hc'' ht''
    · have h0 : stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c'' = 0 :=
        stationRow_eq_zero_of_not_consistent hA hT _ D' μ' _ htw' c'' hD
      have h0' : stationRow ML T mat A readers hreaders ρ (bendFrontE K a D') (bendFrontLabels K act ρ a D' μ' i' i)
          (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c = 0 :=
        stationRow_eq_zero_of_not_consistent hA hT ρ _ _ _ _ c (fun hc => hD ((lcn_castIn _ _ _ ρ).mp hc.2.1).1)
      rw [h0, h0']
      simp

omit W hreaders hA hT in
/-- The constants of the letters of a bend word are in the finite list. -/
theorem bendFactors_cup_mem (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks)
    (e : sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) (hl : ∀ x ∈ sv, M.isLine x.1) :
    ∀ x ∈ bendFactors K ρ U sv c, letterCupConst ML x.1 x.2.1 x.2.2 ∈ letterConsts ML K ∧
      letterCapConst ML x.1 x.2.1 x.2.2 ∈ letterConsts ML K := by
  intro x hx
  obtain ⟨ρ', a, hx1, hx2, -⟩ := bendFactors_spec K U ρ sv c e hl x hx
  rw [hx1]
  exact ⟨⟨a, ρ', x.2.1, x.2.2, hx2.trans hx1, Or.inl rfl⟩, ⟨a, ρ', x.2.1, x.2.2, hx2.trans hx1, Or.inr rfl⟩⟩

omit ML W hreaders hA hT in
/-- Where the line letters meet every block, every letter of a bend word has a summand at the summand on its right. -/
theorem bendFactors_isSome (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c')
    (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks)
    (e : sv.letters = T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) (hl : ∀ x ∈ sv, M.isLine x.1) :
    ∀ x ∈ bendFactors K ρ U sv c, (M.leftOf (x.2.1.drop 1) x.2.2).isSome := by
  intro x hx
  obtain ⟨-, -, -, -, hxl⟩ := bendFactors_spec K U ρ sv c e hl x hx
  obtain ⟨b, hb⟩ := leftOf_lines_total hrow (x.2.1.drop 1) (fun y hy => hxl y (List.mem_of_mem_drop hy)) x.2.2
  rw [hb]
  rfl

/-- **Lemma 14.52 (Rule 3: bends).** Over a datum whose cups and caps of letters have the rows of the turns, whose duals
have the transposed lines and whose line letters meet every block (Step 10: the matchings are bijections of the
summands), at the labels that the tuple gives the new nodes and at the numbers of the fronts (strings of numbered
letters):

1. the scalars come from a finite list (`letterConsts`): the constants of the cups and caps of the letters at their
   pair words, the numbers of their legs and the summands at which they stand;
2. **the disc of a bend**, with the empty port, has at every station `c` the value `κ` (`cupConst`) times the unit of
   the empty port; `κ` is the product of the constants of its letters, one for each letter, from the list; and
   `κ ≠ 0` where the two legs of every letter carry the same number;
3. **a pairing** of two adjacent parts `Y Y^∨` of the front of `Δ'`: `val_Δ(z, c) = κ' · val_Δ'(z, c)` at every
   station, the station unchanged; `κ'` (`capConst`) is the product of the constants of its letters from the list,
   and `κ' ≠ 0` where the two legs of every letter carry the same number;
4. **a wire of the port bent into the front**, the bent leg at the right end of the front:
   `val_Δ(z, c) = κ' · val_Δ'(z, c'')`, `c''` the image of `c` under the matching of the bent letter; `κ'` is the
   constant of the cup of the letter, from the list; where the two legs carry the same number the matching of the
   other leg returns `c''` to `c` and `κ' ≠ 0`. -/
theorem lemma_14_52 [Finite H]
    (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a))
    (hCV : ∀ Y, M.CupVecRows [Y]) (hCapV : ∀ Y, W.CapVecRows [Y]) (hDL : M.DualLines)
    (hdd : ∀ a, R.dual (R.dual a) = a)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') :
    Rule3Clauses ML K hreaders act := by
  refine ⟨letterConsts_finite ML K, fun ρ U tw htw hfront c => ?_, fun ρ p L₀ R₀ U D' μ' tw₁ twg tw₃ h₁ hg h₃ hfront c =>
    ?_, fun ρ p v' a D' μ' tw' htw' i i' hfront hdl c c'' hc'' =>
      rule3_bendFront_station ML K hreaders hA hT hdual hCV hDL hdd ρ a D' μ' tw' htw' i i' hfront hdl c c'' hc''⟩
  · have e := T.letters_selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ) htw
    have hl := selWord_isLine (M := M) (T := T) (hreaders := hreaders) tw (leftLift T.σ (bendWord K U) ρ)
      fun a ha l => hfront a (htw ▸ ha) l
    refine ⟨rule3_bend_station ML K hreaders hA ρ U tw htw hfront c,
      cupConst_eq_prod ML K hreaders hA hT U ρ _ c e hl,
      fun x hx => (bendFactors_cup_mem ML K U ρ _ c e hl x hx).1, fun hd => ?_⟩
    exact (cupConst_ne_zero_iff ML K (hreaders := hreaders) hA hT hdual hCV hDL hdd U ρ _ c e hl).mpr
      fun x hx => ⟨hd x hx, bendFactors_isSome K hrow U ρ _ c e hl x hx⟩
  · have htw : TSel.letters (tw₁ ++ (twg ++ tw₃)) = L₀ ++ (bendWord K U ++ R₀) := by
      rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]
    have eg := T.letters_selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)) hg
    have hlg := selWord_isLine (M := M) (T := T) (hreaders := hreaders) twg
      (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ))
      fun a ha l => hfront a (List.mem_append_right _ (List.mem_append_left _ (hg ▸ ha))) l
    refine ⟨rule3_pairing_station ML K hreaders hA hT ρ U D' μ' tw₁ twg tw₃ h₁ hg h₃ hfront c,
      capConst_eq_prod ML K hreaders hA hT U _ _ _ eg hlg,
      fun x hx => (bendFactors_cup_mem ML K U _ _ _ eg hlg x hx).2, fun hd => ?_⟩
    exact (capConst_ne_zero_iff ML W K (hreaders := hreaders) hA hT hdual hCapV hDL hdd U _ _ _ eg hlg).mpr
      fun x hx => ⟨hd x hx, bendFactors_isSome K hrow U _ _ _ eg hlg x hx⟩

end Printed

/-! ## The numbers of the run on a bend -/

section Run

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (W : WordLines M) {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {act : H → R.Perms → R.Perms}

/-- **The numbers of the front of a bend that the runs give**: the two legs of every letter lie on one run and carry
the number of the letter (Lemma 14.46); `hrd`: a letter and its dual have one number of readers. -/
def bendNums (hrd : ∀ a, readers (K.dual a) = readers a) : TSel readers → TSel readers
  | [] => []
  | ⟨a, i⟩ :: t => ⟨K.dual a, Fin.cast (hrd a).symm i⟩ :: (bendNums hrd t ++ [⟨a, i⟩])

theorem letters_bendNums (hrd : ∀ a, readers (K.dual a) = readers a) :
    ∀ t : TSel readers, TSel.letters (bendNums K hrd t) = bendWord K (TSel.letters t)
  | [] => rfl
  | ⟨a, i⟩ :: t => by
      change K.dual a :: TSel.letters (bendNums K hrd t ++ [⟨a, i⟩]) = K.dual a :: (bendWord K (TSel.letters t) ++ [a])
      rw [tsel_letters_append, letters_bendNums hrd t]
      rfl

/-- **The values of the numbers of a bend word pair up**: the two legs of every letter, from the outside in, carry the
same value. -/
def PairedVals : List (Fin n) → List ℕ → Prop
  | [], l => l = []
  | _ :: U, l => ∃ i m, l = i :: (m ++ [i]) ∧ PairedVals U m

theorem pairedVals_length : ∀ (U : List (Fin n)) (l : List ℕ), PairedVals U l → l.length = (bendWord K U).length
  | [], _, h => by rw [h]; rfl
  | _ :: U, _, ⟨i, m, rfl, h⟩ => by
      simp [bendWord, pairedVals_length U m h]

theorem pairedVals_bendNums (hrd : ∀ a, readers (K.dual a) = readers a) :
    ∀ t : TSel readers, PairedVals (TSel.letters t) ((bendNums K hrd t).map fun x => x.2.val)
  | [] => rfl
  | ⟨a, i⟩ :: t => ⟨i.val, (bendNums K hrd t).map fun x => x.2.val, by simp [bendNums], pairedVals_bendNums hrd t⟩

theorem selWord_vals : ∀ (tw : TSel readers) (l : H),
    (T.selWord readers hreaders tw l).map (fun x => x.2.val) = tw.map fun x => x.2.val
  | [], _ => rfl
  | ⟨a, i⟩ :: rest, l => by
      change (finCongr (hreaders l a).symm i).val :: (T.selWord readers hreaders rest (T.σ a * l)).map
        (fun x => x.2.val) = i.val :: rest.map fun x => x.2.val
      rw [selWord_vals rest]
      rfl

theorem posOf_eq_map (sw : SelWord R) (k : ℕ) : R.posOf sw k = ((sw.map fun x => x.2.val)[k]?).getD 0 := by
  simp [RecordDatum.posOf, List.getElem?_map]

/-- **Where the numbers pair up, the two legs of every letter of a bend word carry the same number.** -/
theorem legsAgree_of_pairedVals : ∀ (U : List (Fin n)) (ρ : H) (sv : SelWord R) (c : Fin M.blocks),
    PairedVals U (sv.map fun x => x.2.val) → ∀ x ∈ bendFactors K ρ U sv c, TurnDiag 1 (R.posOf x.2.1)
  | [], _, _, _, _, x, hx => absurd hx (by simp [bendFactors])
  | a :: U, ρ, sv, c, ⟨i, m, hl, hU⟩, x, hx => by
      have hm := pairedVals_length K U m hU
      rcases List.mem_cons.mp hx with rfl | hx
      · intro k hk
        obtain rfl : k = 0 := by omega
        have hv : ((sv.take 1 ++ (sv.drop 1).drop (bendWord K U).length).map fun x => x.2.val) = [i, i] := by
          rw [List.map_append, List.map_take, List.map_drop, List.map_drop, hl, ← hm]
          simp
        change R.posOf (sv.take 1 ++ (sv.drop 1).drop (bendWord K U).length) 0 =
          R.posOf (sv.take 1 ++ (sv.drop 1).drop (bendWord K U).length) 1
        rw [posOf_eq_map, posOf_eq_map, hv]
        rfl
      · refine legsAgree_of_pairedVals U _ _ _ ?_ x hx
        rw [List.map_take, List.map_drop, hl, ← hm]
        simpa using hU

variable (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
  (hdual : ∀ (l : H) (a : Fin n), T.lo (T.σ a * l) (K.dual a) = R.dual (T.lo l a))
  (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a)
  (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c')
  (hrd : ∀ a, readers (K.dual a) = readers a)

include hA hT hdual hDL hdd hrow in
omit W in
/-- **The disc of a bend has a nonzero value at every station**, at the numbers that the runs give its front. -/
theorem cupConst_ne_zero_run (hCV : ∀ Y, M.CupVecRows [Y]) (ρ : H) (tU : TSel readers)
    (hfront : ∀ a ∈ bendWord K (TSel.letters tU), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    cupConst ML K hreaders ρ (TSel.letters tU)
      (T.selWord readers hreaders (bendNums K hrd tU) (leftLift T.σ (bendWord K (TSel.letters tU)) ρ)) c ≠ 0 := by
  have e := T.letters_selWord readers hreaders (bendNums K hrd tU) (leftLift T.σ (bendWord K (TSel.letters tU)) ρ)
    (letters_bendNums K hrd tU)
  have hl := selWord_isLine (M := M) (T := T) (hreaders := hreaders) (bendNums K hrd tU)
    (leftLift T.σ (bendWord K (TSel.letters tU)) ρ) fun a ha l => hfront a (letters_bendNums K hrd tU ▸ ha) l
  refine (cupConst_ne_zero_iff ML K (hreaders := hreaders) hA hT hdual hCV hDL hdd _ ρ _ c e hl).mpr fun x hx =>
    ⟨legsAgree_of_pairedVals K _ ρ _ c ?_ x hx, bendFactors_isSome K hrow _ ρ _ c e hl x hx⟩
  rw [selWord_vals]
  exact pairedVals_bendNums K hrd tU

include hA hT hdual hDL hdd hrow in
/-- **A pairing has a nonzero constant at every station**, at the numbers that the runs give the paired parts. -/
theorem capConst_ne_zero_run (hCapV : ∀ Y, W.CapVecRows [Y]) (ρ : H) (tU : TSel readers)
    (hfront : ∀ a ∈ bendWord K (TSel.letters tU), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    capConst ML K hreaders ρ (TSel.letters tU)
      (T.selWord readers hreaders (bendNums K hrd tU) (leftLift T.σ (bendWord K (TSel.letters tU)) ρ)) c ≠ 0 := by
  have e := T.letters_selWord readers hreaders (bendNums K hrd tU) (leftLift T.σ (bendWord K (TSel.letters tU)) ρ)
    (letters_bendNums K hrd tU)
  have hl := selWord_isLine (M := M) (T := T) (hreaders := hreaders) (bendNums K hrd tU)
    (leftLift T.σ (bendWord K (TSel.letters tU)) ρ) fun a ha l => hfront a (letters_bendNums K hrd tU ▸ ha) l
  refine (capConst_ne_zero_iff ML W K (hreaders := hreaders) hA hT hdual hCapV hDL hdd _ ρ _ c e hl).mpr fun x hx =>
    ⟨legsAgree_of_pairedVals K _ ρ _ c ?_ x hx, bendFactors_isSome K hrow _ ρ _ c e hl x hx⟩
  rw [selWord_vals]
  exact pairedVals_bendNums K hrd tU

include hA hdual hDL hdd hrow in
omit W in
/-- **A wire of the port bent into the front has a nonzero constant at every station**, its two legs carrying the
number of their run. -/
theorem bentConst_ne_zero_run (hCV : ∀ Y, M.CupVecRows [Y]) (ρ : H) (a : Fin n) (i : Fin (readers a))
    (hla : ∀ l, M.isLine (T.lo l a)) (hld : ∀ l, M.isLine (T.lo l (K.dual a))) (c : Fin M.blocks) :
    letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
      [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) (Fin.cast (hrd a).symm i),
        slotAt hreaders (leftLift T.σ [a] ρ) a i] c ≠ 0 := by
  set t := slotAt hreaders (leftLift T.σ [a] ρ) a i with ht
  set t' := slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) (Fin.cast (hrd a).symm i)
    with ht'def
  have ep : SelWord.letters [t', t] = T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ) := by
    rw [show [K.dual a, a] = [K.dual a] ++ [a] from rfl, T.word_tensorOut]
    rfl
  have hl2 : ∀ y ∈ [t', t], M.isLine y.1 := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hld _
    · exact hla _
  have hsome : (M.leftOf ([t', t].drop 1) c).isSome := by
    obtain ⟨b, hb⟩ := leftOf_lines_total hrow [t] (fun y hy => hl2 y (List.mem_cons_of_mem _ hy)) c
    change (M.leftOf [t] c).isSome
    rw [hb]
    rfl
  have hdiag : TurnDiag 1 (R.posOf [t', t]) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [RecordDatum.posOf, t, t', slotAt]
  exact (letterCupConst_ne_zero_iff_diag ML K (hreaders := hreaders) hA hdual hDL hdd ρ a (hCV _) [t', t] ep
    hl2 c).mpr ⟨hdiag, hsome⟩

end Run

end SymPlGH.Paper.StepsDiscs
