module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Close
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3BendExp
public import SymPlGH.Paper.Section14PlusLeafIdent
public import SymPlGH.Even.Direct.Route.RouteMirrorLabels

/-!
# Rule 3 at the pairing of a closing of `D⁺`, as it is expanded (Lemma 14.52, in the proof of Lemma 14.36)

The pairing of a closing is the cap of the port of a node of the program; written out it is the read cap of the word
`w` of the port, the readers of `w^∨ w` followed by the genuine cap of `w`, the cap of the first letter of `w` innermost
(`wordCap`). Read in the signature with mirrors, the genuine cap of a letter is the cap of the kit of loops at its datum
letter, so the genuine cap of `w` is a tree of natural coupons with the value of the identity pairing on the bend word of
the reversed string of its datum letters (`bendWord_reverse_map`). The identities of the rest of the front are products
of identities (`leafIdent`), which reduce to identities (`idleReduction_mirrors_leafIdent`), and the readers read in the
signature with mirrors are the readers at the numbers they read (`mirrors_readsOn_props`). So the value of the disc at a
station is `κ'` times the value of the paired disc at the numbers read by the readers (`stationRow_mirrors_close`).

* `bendWord_append`, `bendWord_reverse_map`: the bend word of a reversed string of datum letters;
* `mirrors_readsOn_props`: **the readers read in the signature with mirrors** at consistent labels;
* `idleReduction_mirrors_leafIdent`: the products of identities read in the signature with mirrors reduce to identities;
* `stationRow_mirrors_close`, `stationRow_mirrors_close_ne_zero_iff`: **Rule 3 at the pairing of a closing**;
* `expandVars_closePairing`: the expansion of a term followed by the pairing of a closing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs LiftedLetters
open SymPlGH.Record.Direct (readsOn readCap wordCap letterCapOf portWordAt dualLetter datumCap MapRep capRep
  ForcedBy mapRep_wordCap Letter Word WordProgram CExpr dualWord_cons)
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The bend word of a reversed string -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A)

/-- The bend word of a concatenation: the duals of the outer string, the bend word of the inner one, the outer string
reversed. -/
theorem bendWord_append : ∀ U V : List (Fin n),
    bendWord K (U ++ V) = U.map K.dual ++ (bendWord K V ++ U.reverse)
  | [], V => by simp
  | u :: U, V => by
      simp only [List.cons_append, bendWord, bendWord_append U V, List.map_cons, List.reverse_cons,
        List.append_assoc]

/-- **The bend word of the reversed string of the datum letters of a word** is the word of the cap of the word: its
dual word followed by the word, in datum letters. -/
theorem bendWord_reverse_map (lo : Letter → Fin n) (hKd : ∀ x, K.dual (lo x) = lo (dualLetter x)) :
    ∀ w : Word, bendWord K (w.map lo).reverse = (WordNode.dualWord w ++ w).map lo
  | [] => by simp [bendWord, WordNode.dualWord]
  | x :: w => by
      rw [List.map_cons, List.reverse_cons, bendWord_append, dualWord_cons]
      simp only [bendWord, List.map_reverse, List.map_map, List.reverse_reverse, List.map_append,
        List.map_cons, List.append_assoc, List.cons_append, List.nil_append, hKd]
      simp [WordNode.dualWord, List.map_reverse, Function.comp_def, hKd, dualLetter]

end Words

/-! ## The readers and the identities read in the signature with mirrors -/

section Mirrors

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

/-- The identities of a labelled expression pass a juxtaposition with a first factor. -/
theorem sigma_tensor_congr {G : Type} {r : Fin n → ℕ} {u v u' v' : List (Fin n)} (e : Expr S' u v)
    (g g' : Expr S' u' v') (k : G) (x : Expr.Labels G r e) (y : Expr.Labels G r g) (y' : Expr.Labels G r g')
    (h : (⟨g, y⟩ : Σ e : Expr S' u' v', Expr.Labels G r e) = ⟨g', y'⟩) :
    (⟨Expr.tensor e g, (k, x, y)⟩ : Σ e : Expr S' (u ++ u') (v ++ v'), Expr.Labels G r e) =
      ⟨Expr.tensor e g', (k, x, y')⟩ := by
  cases h
  rfl

/-- **The products of identities read along a map of coupon types reduce to identities.** -/
theorem idleReduction_mirrors_leafIdent {G : Type} [One G] {r : Fin n → ℕ} :
    ∀ (w : List (Fin n)) (ℓ : Expr.Labels G r (leafIdent S w)),
      IdleReduction (Expr.mapSig f hin hout (leafIdent S w)) (Expr.id w) (Expr.labelsMap G r f hin hout _ ℓ) 1
  | [], _ => .wire
  | [_], _ => .wire
  | _ :: b :: w, ℓ => .join .wire (idleReduction_mirrors_leafIdent (b :: w) ℓ.2.2)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {H : Type} [Group H]
  {T : LiftedLetters R n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- The readers read along a map of coupon types are the readers, with the same numbers read. -/
theorem mapSig_readsOn_sigma : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) w)),
    ∃ ℓ' : Expr.Labels R.Perms readers (readsOn (S := S') w),
      (⟨Expr.mapSig f hin hout (readsOn w), Expr.labelsMap R.Perms readers f hin hout _ ℓ⟩ :
        Σ e : Expr S' w w, Expr.Labels R.Perms readers e) = ⟨readsOn w, ℓ'⟩ ∧
      tselOfReads w ℓ' = tselOfReads w ℓ
  | [], ℓ => ⟨ℓ, rfl, rfl⟩
  | a :: w, ℓ => by
      obtain ⟨ℓ', h1, h2⟩ := mapSig_readsOn_sigma w ℓ.2.2
      refine ⟨(ℓ.1, ℓ.2.1, ℓ'), ?_, ?_⟩
      · exact sigma_tensor_congr (G := R.Perms) (r := readers) (Expr.read (S := S') a)
          (Expr.mapSig f hin hout (readsOn w)) (readsOn w) ℓ.1 ℓ.2.1
          (Expr.labelsMap R.Perms readers f hin hout _ ℓ.2.2) ℓ' h1
      · change (⟨a, ℓ.2.1.2⟩ :: tselOfReads w ℓ' : TSel readers) = ⟨a, ℓ.2.1.2⟩ :: tselOfReads w ℓ.2.2
        rw [h2]

include hreaders in
/-- **The readers read along a map of coupon types, at consistent labels**, have the top label `1` and the value of the
transported readers of their word at the numbers they read. -/
theorem mirrors_readsOn_props (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (w : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) w))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.mapSig f hin hout (readsOn w)) (Expr.labelsMap R.Perms readers f hin hout _ ℓ)) :
    Expr.top (Expr.mapSig f hin hout (readsOn w)) (Expr.labelsMap R.Perms readers f hin hout _ ℓ) = 1 ∧
      T.unitL laws mat A readers hreaders ρ (Expr.mapSig f hin hout (readsOn w))
          (Expr.labelsMap R.Perms readers f hin hout _ ℓ) =
        T.selAtL laws w (leftLift T.σ w ρ) (TSel.pos (tselOfReads w ℓ)) := by
  obtain ⟨ℓ', h1, h2⟩ := mapSig_readsOn_sigma f hin hout w ℓ
  have key : ∀ X : Σ e : Expr S' w w, Expr.Labels R.Perms readers e, X = ⟨readsOn w, ℓ'⟩ →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ X.1 X.2 →
      Expr.top X.1 X.2 = 1 ∧ T.unitL laws mat A readers hreaders ρ X.1 X.2 =
        T.selAtL laws w (leftLift T.σ w ρ) (TSel.pos (tselOfReads w ℓ')) := by
    rintro X rfl hc
    exact ⟨top_readsOn_consistent hA _ _ _ hc,
      by rw [T.unitL_readsOn readers hreaders hA hT _ _ _ hc, pos_tselOfReads]⟩
  rw [← h2]
  exact key _ h1 hc

end Mirrors

/-! ## Rule 3 at the pairing of a closing -/

section Close

variable {L : ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))
  {R : RecordDatum L} {laws : R.Laws} {H : Type} [Group H] {T : LiftedLetters R D₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (D₀.withMirrors.signature.output k))
    (WordIdx T.dim (D₀.withMirrors.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T D₀.withMirrors.signature mat A)
  (hKd : ∀ b, K.dual b = D₀.dual b) (hKcap : ∀ b, K.cap b = D₀.embedIdx (datumCap D₀ b))
  {readers : Fin D₀.letters → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}

include hKcap in
/-- **The genuine cap of a letter read in the signature with mirrors** is the cap of the kit of loops at its datum
letter. -/
theorem toMirrors_letterCap_heq (x : Letter) :
    HEq (D₀.toMirrors (letterCapOf lo hdual x)) (K.capE (lo x)) := by
  unfold letterCapOf LoopCaps.capE
  refine (toMirrors_castTarget D₀ _ _).trans ((toMirrors_castSource D₀ _ _).trans
    ((toMirrors_coupon D₀ _).trans ((heq_coupon ?_).trans (heq_couponCast _ _ _).symm)))
  rw [hKcap]

include hKd hKcap in
/-- **The genuine cap of a word read in the signature with mirrors** is a tree of natural coupons, untwisted, with the
value of the identity pairing. -/
theorem mirrors_wordCap_props (w : Word) :
    ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
        (D₀.toMirrors (wordCap lo (letterCapOf lo hdual) w)) ∧
      Expr.Untwisted T.σ (D₀.toMirrors (wordCap lo (letterCapOf lo hdual) w)) ∧
      MapRep T.dim mat (D₀.toMirrors (wordCap lo (letterCapOf lo hdual) w)) (capRep w.length) := by
  have e : D₀.toMirrors (wordCap lo (letterCapOf lo hdual) w) =
      wordCap lo (fun a => D₀.toMirrors (letterCapOf lo hdual a)) w :=
    mapSig_wordCap D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx lo _ w
  have hp : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
        (D₀.toMirrors (letterCapOf lo hdual a)) ∧ Expr.Untwisted T.σ (D₀.toMirrors (letterCapOf lo hdual a)) ∧
        MapRep T.dim mat (D₀.toMirrors (letterCapOf lo hdual a)) (capRep 1) := fun a =>
    capE_props_of_heq K _ (lo a) (by rw [hKd, hdual]) (toMirrors_letterCap_heq D₀ lo hdual K hKcap a)
  rw [e]
  exact ⟨forcedBy_wordCap lo _ (fun a => (hp a).1) w, untwisted_wordCap T.σ lo _ (fun a => (hp a).2.1) w,
    mapRep_wordCap (fun a => (hp a).2.2) w⟩

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- The term of a disc followed by the pairing of a closing of the word `w`, as it is expanded: the identities of the rest
`Lm`, `Rm` of the front as products of identities, the read cap of `w` between them. -/
abbrev closeTermE {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm))) :
    Expr D₀.signature p (Lm ++ ([] ++ Rm)) :=
  Expr.comp eD (Expr.tensor (leafIdent D₀.signature Lm)
    (Expr.tensor (readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm)))

include hKd hKcap in
set_option maxHeartbeats 1600000 in
/-- **Rule 3 at the pairing of a closing of `D⁺`, as it is expanded** (Lemma 14.52, in the proof of Lemma 14.36): let the
term of a disc be `eD` followed by the read cap of the word `w` of a port, between the products of identities of the rest
`Lm`, `Rm` of the front, a string of line letters. Read in the signature with mirrors at consistent labels `μ`, at the
numbers `tw₁`, `tw₃` of `Lm`, `Rm`, the value of the disc at every station is `κ'` times the value of the paired disc at
the numbers `tw₁`, the numbers `twg` read by the readers of the cap, `tw₃`; `κ'` is the constant of Lemma 14.52 of the
reversed string of the datum letters of `w`, whose bend word is the word `w^∨ w` of the cap. -/
theorem stationRow_mirrors_close (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm)))
    (μ : Expr.Labels R.Perms readers (closeTermE D₀ lo hdual Lm Rm w eD))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (D₀.toMirrors (closeTermE D₀ lo hdual Lm Rm w eD))
      (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ))
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = Lm) (h₃ : TSel.letters tw₃ = Rm)
    (hl : ∀ a ∈ Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (D₀.toMirrors (closeTermE D₀ lo hdual Lm Rm w eD))
        (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ) (tw₁ ++ tw₃)
        (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
      capConst ML K hreaders (leftLift T.σ Rm ρ) (w.map lo).reverse
          (T.selWord readers hreaders (tselOfReads _ μ.2.2.2.2.2.1.2.1)
            (leftLift T.σ ((WordNode.dualWord w ++ w).map lo) (leftLift T.σ Rm ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) •
        stationRow ML T mat A readers hreaders ρ (D₀.toMirrors eD)
          (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.1)
          (tw₁ ++ (tselOfReads _ μ.2.2.2.2.2.1.2.1 ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, letters_tselOfReads, h₃]) c := by
  have hbw := bendWord_reverse_map K lo (fun x => by rw [hKd, hdual]) w
  obtain ⟨hF, hU, hrep⟩ := mirrors_wordCap_props D₀ lo hdual K hKd hKcap w
  have hrep' : MapRep T.dim mat (D₀.toMirrors (wordCap lo (letterCapOf lo hdual) w))
      (capRep ((w.map lo).reverse).length) := by
    rw [List.length_reverse, List.length_map]
    exact hrep
  exact stationRow_closeExp K ML hcl hA hT ρ (w.map lo).reverse hbw.symm (D₀.toMirrors eD)
    (D₀.toMirrors (leafIdent D₀.signature Lm)) (D₀.toMirrors (readsOn _))
    (D₀.toMirrors (wordCap lo (letterCapOf lo hdual) w)) (D₀.toMirrors (leafIdent D₀.signature Rm)) hF hU hrep'
    _ hc (idleReduction_mirrors_leafIdent D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx Lm μ.2.2.2.1)
    (idleReduction_mirrors_leafIdent D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx Rm μ.2.2.2.2.2.2)
    (tselOfReads _ μ.2.2.2.2.2.1.2.1) (letters_tselOfReads _ _)
    (fun hc' => mirrors_readsOn_props D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (hreaders := hreaders) hA hT _
      _ _ hc') tw₁ tw₃ h₁ h₃ hl c

include hKd hKcap in
/-- **The set identity of Rule 3 at the pairing of a closing of `D⁺`** (Lemma 14.52, in the proof of Lemma 14.36): under
the hypotheses of `stationRow_mirrors_close`, the value of the disc at the station does not vanish exactly where `κ' ≠ 0`
and the value of the paired disc at the numbers `tw₁`, `twg`, `tw₃` does not vanish; where the two legs of every letter
of the cap carry the same number, `κ' ≠ 0`. -/
theorem stationRow_mirrors_close_ne_zero_iff (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm)))
    (μ : Expr.Labels R.Perms readers (closeTermE D₀ lo hdual Lm Rm w eD))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (D₀.toMirrors (closeTermE D₀ lo hdual Lm Rm w eD))
      (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ))
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = Lm) (h₃ : TSel.letters tw₃ = Rm)
    (hl : ∀ a ∈ Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    (stationRow ML T mat A readers hreaders ρ (D₀.toMirrors (closeTermE D₀ lo hdual Lm Rm w eD))
        (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ) (tw₁ ++ tw₃)
        (by rw [tsel_letters_append, h₁, h₃]; rfl) c ≠ 0 ↔
      capConst ML K hreaders (leftLift T.σ Rm ρ) (w.map lo).reverse
          (T.selWord readers hreaders (tselOfReads _ μ.2.2.2.2.2.1.2.1)
            (leftLift T.σ ((WordNode.dualWord w ++ w).map lo) (leftLift T.σ Rm ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) ≠ 0 ∧
        stationRow ML T mat A readers hreaders ρ (D₀.toMirrors eD)
          (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.1)
          (tw₁ ++ (tselOfReads _ μ.2.2.2.2.2.1.2.1 ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, letters_tselOfReads, h₃]) c ≠ 0) ∧
    (LegsAgree K (leftLift T.σ Rm ρ) (w.map lo).reverse
        (T.selWord readers hreaders (tselOfReads _ μ.2.2.2.2.2.1.2.1)
          (leftLift T.σ ((WordNode.dualWord w ++ w).map lo) (leftLift T.σ Rm ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) →
      capConst ML K hreaders (leftLift T.σ Rm ρ) (w.map lo).reverse
          (T.selWord readers hreaders (tselOfReads _ μ.2.2.2.2.2.1.2.1)
            (leftLift T.σ ((WordNode.dualWord w ++ w).map lo) (leftLift T.σ Rm ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) ≠ 0) := by
  refine ⟨?_, capConst_ne_zero_of_legsAgree K ML hcl ρ (w.map lo).reverse
    (bendWord_reverse_map K lo (fun x => by rw [hKd, hdual]) w).symm _ tw₃ (letters_tselOfReads _ _) h₃
    (fun a ha => hl a (List.mem_append_right _ ha)) c⟩
  rw [stationRow_mirrors_close D₀ lo hdual K hKd hKcap ML hcl hA hT ρ Lm Rm w eD μ hc tw₁ tw₃ h₁ h₃ hl c,
    smul_ne_zero_iff]

end Close

/-! ## The expansion of a term followed by the pairing of a closing -/

section Expansion

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (hdual : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
  (hcap : ∀ w, P.X.cap w = some (readCap P.X.letterOf (letterCapOf P.X.letterOf hdual) w))

include hcap in
/-- **The expansion of a term followed by the pairing of a closing**: the expansion of the term `cD`, followed by the
products of identities of the listed strings `Lw`, `Rw` around the read cap of the word of the port `q`. -/
theorem expandVars_closePairing (cD : CExpr P.R.signature) (Lw Rw : Word) (hL : Cat.Listed Lw) (hR : Cat.Listed Rw)
    (q : ℕ × Bool) {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (he : CExpr.expandVars P.X (Cat.plusProgram ws)
      (.comp cD (.tensor (flatten Cat ws (.ident Lw)) (.tensor (.cap q) (flatten Cat ws (.ident Rw))))) =
        some (E, ps)) :
    ∃ (u : List (Fin P.R.letters))
      (eD : Expr P.R.signature u (Lw.map P.X.letterOf ++ ((WordNode.dualWord (portWordAt (Cat.plusProgram ws) q) ++
        portWordAt (Cat.plusProgram ws) q).map P.X.letterOf ++ Rw.map P.X.letterOf))) (pD : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) cD = some (⟨u, _, eD⟩, pD) ∧
      E = ⟨u, _, closeTermE P.R P.X.letterOf hdual (Lw.map P.X.letterOf) (Rw.map P.X.letterOf)
        (portWordAt (Cat.plusProgram ws) q) eD⟩ := by
  obtain ⟨u, v₀, w₀, eD, eP, pD, pP, hD, hP, hE, -⟩ := expandVars_comp_inv he
  obtain ⟨ua, va, ub, vb, eL, eT, pL, pT, hL', hT', hE₂, -⟩ := expandVars_tensor_inv hP
  obtain ⟨uc, vc, ud, vd, eC, eR, pC, pR, hC', hR', hE₃, -⟩ := expandVars_tensor_inv hT'
  rw [expandVars_flatten_ident Cat ws Lw hL] at hL'
  rw [expandVars_flatten_ident Cat ws Rw hR] at hR'
  simp only [CExpr.expandVars, hcap, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hC'
  simp only [Option.some.injEq, Prod.mk.injEq] at hL' hR'
  obtain ⟨hL', -⟩ := hL'
  obtain ⟨hR', -⟩ := hR'
  obtain ⟨hC', -⟩ := hC'
  cases hL'
  cases hR'
  cases hC'
  cases hE₃
  cases hE₂
  cases hE
  exact ⟨u, eD, pD, hD, rfl⟩

end Expansion

end SymPlGH.Paper.Section14Record
