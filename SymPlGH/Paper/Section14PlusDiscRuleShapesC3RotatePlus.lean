module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Rotate
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3ClosePlus

/-!
# Rule 3 at the pairing of a rotation of `D⁺`, as it is expanded (Lemma 14.52, in the proof of Lemma 14.36)

The pairing of a rotation is the cap of the leaf ports of the string `Y` (`PlusCatalogue.capPorts`), the first letter
innermost. Written out (`rotCapE`), the cap of each leaf port is the read cap of its letter, between the products of
identities of the legs of the outer letters, and the caps of the outer letters follow, their source cast to the words
of the composite. Read in the signature with mirrors, at consistent labels, its value is the identity pairing after the
transported readers of `Y^∨ Y` at the numbers its readers read (`capChain_rotE`, by `capChain_step`). So the value of the
disc at a station is `κ'` times the value of the paired disc at these numbers (`stationRow_mirrors_rotate`).

* `mirReads`, `mirReads_props`: the readers read along a map of coupon types, at any labels;
* `rotWord`, `rotCapE`, `rotTselM`: the expanded pairing of a rotation and the numbers read by its readers;
* `capChain_rotE`: **the value of the pairing of a rotation**;
* `stationRow_mirrors_rotate`, `stationRow_mirrors_rotate_ne_zero_iff`: **Rule 3 at the pairing of a rotation**;
* `expandVars_capPorts_leaf`, `expandVars_rotatePairing`: the expansion of the cap of the leaf ports of a string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs LiftedLetters
open SymPlGH.Record.Direct (readsOn readCap wordCap letterCapOf portWordAt dualLetter datumCap MapRep capRep
  ForcedBy Letter Word WordProgram CExpr dualWord_cons castSource)
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Readers and identities read along a map of coupon types, at any labels -/

section MirrorsAny

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

/-- **The products of identities read along a map of coupon types reduce to identities**, at any labels. -/
theorem idleReduction_mapSig_leafIdent {G : Type} [One G] {r : Fin n → ℕ} :
    ∀ (w : List (Fin n)) (ν : Expr.Labels G r (Expr.mapSig f hin hout (leafIdent S w))),
      IdleReduction (Expr.mapSig f hin hout (leafIdent S w)) (Expr.id w) ν 1
  | [], _ => .wire
  | [_], _ => .wire
  | _ :: b :: w, ν => .join .wire (idleReduction_mapSig_leafIdent (b :: w) ν.2.2)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {H : Type} [Group H]
  {T : LiftedLetters R n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- **The numbers read by the readers read along a map of coupon types.** -/
def mirReads : (w : List (Fin n)) → Expr.Labels R.Perms readers (Expr.mapSig f hin hout (readsOn (S := S) w)) →
    TSel readers
  | [], _ => []
  | a :: w, ν => ⟨a, ν.2.1.2⟩ :: mirReads w ν.2.2

/-- The readers read along a map of coupon types are the readers, with the same numbers read. -/
theorem mapSig_readsOn_sigma_any : ∀ (w : List (Fin n))
    (ν : Expr.Labels R.Perms readers (Expr.mapSig f hin hout (readsOn (S := S) w))),
    ∃ ν' : Expr.Labels R.Perms readers (readsOn (S := S') w),
      (⟨Expr.mapSig f hin hout (readsOn w), ν⟩ : Σ e : Expr S' w w, Expr.Labels R.Perms readers e) =
        ⟨readsOn w, ν'⟩ ∧ tselOfReads w ν' = mirReads f hin hout w ν
  | [], ν => ⟨ν, rfl, rfl⟩
  | a :: w, ν => by
      obtain ⟨ν', h1, h2⟩ := mapSig_readsOn_sigma_any w ν.2.2
      refine ⟨(ν.1, ν.2.1, ν'), ?_, ?_⟩
      · exact sigma_tensor_congr (G := R.Perms) (r := readers) (Expr.read (S := S') a)
          (Expr.mapSig f hin hout (readsOn w)) (readsOn w) ν.1 ν.2.1 ν.2.2 ν' h1
      · change (⟨a, ν.2.1.2⟩ :: tselOfReads w ν' : TSel readers) = ⟨a, ν.2.1.2⟩ :: mirReads f hin hout w ν.2.2
        rw [h2]

/-- The numbers read by the readers at the labels of a labelling of the readers are those it reads. -/
theorem mirReads_labelsMap : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) w)),
    mirReads f hin hout w (Expr.labelsMap R.Perms readers f hin hout _ ℓ) = tselOfReads w ℓ
  | [], _ => rfl
  | a :: w, ℓ => by
      change (⟨a, ℓ.2.1.2⟩ :: mirReads f hin hout w (Expr.labelsMap R.Perms readers f hin hout _ ℓ.2.2) :
        TSel readers) = ⟨a, ℓ.2.1.2⟩ :: tselOfReads w ℓ.2.2
      rw [mirReads_labelsMap w ℓ.2.2]

include hreaders in
/-- **The readers read along a map of coupon types, at consistent labels**, have the top label `1` and the value of the
transported readers of their word at the numbers they read. -/
theorem mirReads_props (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (w : List (Fin n)) (ρ : H)
    (ν : Expr.Labels R.Perms readers (Expr.mapSig f hin hout (readsOn (S := S) w)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.mapSig f hin hout (readsOn w)) ν) :
    TSel.letters (mirReads f hin hout w ν) = w ∧ Expr.top (Expr.mapSig f hin hout (readsOn w)) ν = 1 ∧
      T.unitL laws mat A readers hreaders ρ (Expr.mapSig f hin hout (readsOn w)) ν =
        T.selAtL laws w (leftLift T.σ w ρ) (TSel.pos (mirReads f hin hout w ν)) := by
  obtain ⟨ν', h1, h2⟩ := mapSig_readsOn_sigma_any f hin hout w ν
  have key : ∀ X : Σ e : Expr S' w w, Expr.Labels R.Perms readers e, X = ⟨readsOn w, ν'⟩ →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ X.1 X.2 →
      Expr.top X.1 X.2 = 1 ∧ T.unitL laws mat A readers hreaders ρ X.1 X.2 =
        T.selAtL laws w (leftLift T.σ w ρ) (TSel.pos (tselOfReads w ν')) := by
    rintro X rfl hc
    exact ⟨top_readsOn_consistent hA _ _ _ hc,
      by rw [T.unitL_readsOn readers hreaders hA hT _ _ _ hc, pos_tselOfReads]⟩
  rw [← h2]
  exact ⟨letters_tselOfReads _ _, key _ h1 hc⟩

/-- The labels of an expression with a cast source, read along a map of coupon types, are those of the expression read
along the map. -/
def labelsOfMapCast {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ν : Expr.Labels R.Perms readers (Expr.mapSig f hin hout (castSource h e))) :
    Expr.Labels R.Perms readers (Expr.mapSig f hin hout e) := by
  subst h
  exact ν

/-- **The value of the identity pairing after readers survives a cast of the source read along a map.** -/
theorem capChain_mapCast (k : ℕ) {u u' : List (Fin n)} (h : u = u') (e : Expr S u [])
    (g : Expr.Labels R.Perms readers (Expr.mapSig f hin hout e) → TSel readers)
    (hE : CapChainVal laws T mat A readers hreaders act k (Expr.mapSig f hin hout e) g) :
    CapChainVal laws T mat A readers hreaders act k (Expr.mapSig f hin hout (castSource h e))
      (fun ν => g (labelsOfMapCast f hin hout h e ν)) := by
  subst h
  exact hE

end MirrorsAny

/-! ## The expanded pairing of a rotation -/

section Rotate

variable {L : ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))

/-- The word of the expanded pairing of a rotation of `Y`, as the expansion writes it. -/
def rotWord : Word → List (Fin D₀.letters)
  | [] => []
  | [x] => (WordNode.dualWord [x] ++ [x]).map lo
  | x :: y :: Y => (WordNode.dualWord (y :: Y)).map lo ++ ((WordNode.dualWord [x] ++ [x]).map lo ++ (y :: Y).map lo)

/-- The word of the expanded pairing of a rotation of `Y` is the word `Y^∨ Y`. -/
theorem rotWord_eq : ∀ Y : Word, rotWord D₀ lo Y = (WordNode.dualWord Y ++ Y).map lo
  | [] => by simp [rotWord, WordNode.dualWord]
  | [_] => rfl
  | x :: y :: Y => by
      rw [rotWord, show WordNode.dualWord (x :: y :: Y) = WordNode.dualWord (y :: Y) ++ WordNode.dualWord [x] by
        rw [dualWord_cons x (y :: Y)]; simp [WordNode.dualWord]]
      simp only [List.map_append, List.append_assoc, List.map_cons, List.cons_append, List.map_nil, List.nil_append]

theorem rotWord_mid (y : Letter) (Y : Word) :
    rotWord D₀ lo (y :: Y) = (WordNode.dualWord (y :: Y)).map lo ++ ([] ++ (y :: Y).map lo) := by
  rw [rotWord_eq, List.map_append, List.nil_append]

/-- **The expanded pairing of a rotation of `Y`**: the read cap of the first letter between the products of identities of
the legs of the other letters, followed by the expanded pairing of the rest, its source cast to the words of the
composite. -/
def rotCapE : (Y : Word) → Expr D₀.signature (rotWord D₀ lo Y) []
  | [] => Expr.id []
  | [x] => readCap lo (letterCapOf lo hdual) [x]
  | x :: y :: Y => Expr.comp (Expr.tensor (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo))
      (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature ((y :: Y).map lo))))
      (castSource (rotWord_mid D₀ lo y Y) (rotCapE (y :: Y)))

variable {R : RecordDatum L} {laws : R.Laws} {H : Type} [Group H] {T : LiftedLetters R D₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (D₀.withMirrors.signature.output k))
    (WordIdx T.dim (D₀.withMirrors.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T D₀.withMirrors.signature mat A)
  (hKd : ∀ b, K.dual b = D₀.dual b) (hKcap : ∀ b, K.cap b = D₀.embedIdx (datumCap D₀ b))
  {readers : Fin D₀.letters → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}

/-- **The numbers read by the readers of the expanded pairing of a rotation**, read in the signature with mirrors: those
of the readers of the first letter inserted after the dual legs of the other letters. -/
def rotTselM : (Y : Word) → Expr.Labels R.Perms readers (D₀.toMirrors (rotCapE D₀ lo hdual Y)) → TSel readers
  | [], _ => []
  | [x], ν => mirReads D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx ((WordNode.dualWord [x] ++ [x]).map lo) ν.2.1
  | x :: y :: Y, ν => tselInsert ((WordNode.dualWord (y :: Y)).map lo).length
      (rotTselM (y :: Y) (labelsOfMapCast D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (rotWord_mid D₀ lo y Y)
        (rotCapE D₀ lo hdual (y :: Y)) ν.2.2))
      (mirReads D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx ((WordNode.dualWord [x] ++ [x]).map lo)
        ν.2.1.2.2.2.1.2.1)

include hKd hKcap in
set_option maxHeartbeats 1600000 in
/-- **The value of the expanded pairing of a rotation** (Lemma 14.52, in the proof of Lemma 14.36): read in the
signature with mirrors, at consistent labels `ν` at every right lift, its top label is `1` and its value is the identity
pairing of the coordinates of `Y^∨ Y` after the transported readers of `Y^∨ Y` at the numbers `rotTselM Y ν` read by its
readers. -/
theorem capChain_rotE (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ Y : Word, CapChainVal laws T mat A readers hreaders act Y.length (D₀.toMirrors (rotCapE D₀ lo hdual Y))
      (rotTselM D₀ lo hdual Y)
  | [] => by
      show CapChainVal laws T mat A readers hreaders act 0 (Expr.id (S := D₀.withMirrors.signature) []) (fun _ => [])
      intro ρ ν hc
      have hν : ν = (1 : R.Perms) := hc
      refine ⟨rfl, hν, (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K), fun y x => ?_, ?_⟩
      · obtain ⟨⟩ := y
        obtain ⟨⟩ := x
        simp [capRep]
        rfl
      · change T.unitL laws mat A readers hreaders ρ (Expr.id []) ν = _
        rw [T.unitL_id hA ρ [] ν hc]
        erw [T.selAtL_nil, Matrix.one_kronecker_one, Matrix.one_mul]
  | [x] => by
      obtain ⟨hF, hU, hrep⟩ := mirrors_wordCap_props D₀ lo hdual K hKd hKcap [x]
      exact capChain_base hA hT 1 (D₀.toMirrors (readsOn ((WordNode.dualWord [x] ++ [x]).map lo)))
        (mirReads D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx ((WordNode.dualWord [x] ++ [x]).map lo))
        (fun ρ ν hc => mirReads_props D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (hreaders := hreaders) hA hT _
          ρ ν hc) _ hF hU hrep
  | x :: y :: Y => by
      obtain ⟨hF, hU, hrep⟩ := mirrors_wordCap_props D₀ lo hdual K hKd hKcap [x]
      have IH := capChain_mapCast D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (y :: Y).length
        (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y)) (rotTselM D₀ lo hdual (y :: Y))
        (capChain_rotE hA hT (y :: Y))
      have hperm : wordPerm T.σ [lo (dualLetter x), lo x] = 1 := by
        rw [show lo (dualLetter x) = K.dual (lo x) by rw [hKd, hdual]]
        exact K.wordPerm_pair (lo x)
      exact capChain_step hA hT (y :: Y).length (p := lo (dualLetter x)) (p' := lo x)
        ((WordNode.dualWord (y :: Y)).map lo) ((y :: Y).map lo)
        (by simp [SymPlGH.Record.Direct.length_dualWord]) (List.length_map _)
        (D₀.toMirrors (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo)))
        (D₀.toMirrors (leafIdent D₀.signature ((y :: Y).map lo)))
        (idleReduction_mapSig_leafIdent D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _)
        (idleReduction_mapSig_leafIdent D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _)
        (D₀.toMirrors (readsOn ((WordNode.dualWord [x] ++ [x]).map lo)))
        (mirReads D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx ((WordNode.dualWord [x] ++ [x]).map lo))
        (fun ρ ν hc => mirReads_props D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (hreaders := hreaders) hA hT _
          ρ ν hc) _ hF hU hrep hperm _ _ IH

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- The term of a disc followed by the pairing of a rotation of `Y`, as it is expanded: the expanded pairing of the
rotation between the products of identities of the rest `Lm`, `Rm` of the front. -/
abbrev rotTermE {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm))) : Expr D₀.signature p (Lm ++ ([] ++ Rm)) :=
  Expr.comp eD (Expr.tensor (leafIdent D₀.signature Lm) (Expr.tensor (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm)))

include hKd hKcap in
set_option maxHeartbeats 1600000 in
/-- **Rule 3 at the pairing of a rotation of `D⁺`, as it is expanded** (Lemma 14.52, in the proof of Lemma 14.36): let
the term of a disc be `eD` followed by the expanded pairing of a rotation of `Y` between the products of identities of
the rest `Lm`, `Rm` of the front, a string of line letters. Read in the signature with mirrors at consistent labels `μ`,
at the numbers `tw₁`, `tw₃` of `Lm`, `Rm`, with `twg` the numbers read by the readers of the pairing, the value of the
disc at every station is `κ'` times the value of the paired disc at the numbers `tw₁`, `twg`, `tw₃`; `κ'` is the constant
of Lemma 14.52 of the reversed string of the datum letters of `Y`, whose bend word is `Y^∨ Y`. The value does not vanish
exactly where `κ' ≠ 0` and the value of the paired disc does not vanish; `κ' ≠ 0` where the two legs of every letter of
`Y` carry the same number. -/
theorem stationRow_mirrors_rotate (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm)))
    (μ : Expr.Labels R.Perms readers (rotTermE D₀ lo hdual Lm Rm Y eD))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (D₀.toMirrors (rotTermE D₀ lo hdual Lm Rm Y eD))
      (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ))
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = Lm) (h₃ : TSel.letters tw₃ = Rm)
    (hl : ∀ a ∈ Lm ++ (rotWord D₀ lo Y ++ Rm), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    ∃ hg : TSel.letters (rotTselM D₀ lo hdual Y
        (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1)) =
        rotWord D₀ lo Y,
      stationRow ML T mat A readers hreaders ρ (D₀.toMirrors (rotTermE D₀ lo hdual Lm Rm Y eD))
          (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ) (tw₁ ++ tw₃)
          (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
        capConst ML K hreaders (leftLift T.σ Rm ρ) (Y.map lo).reverse
            (T.selWord readers hreaders (rotTselM D₀ lo hdual Y
              (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1))
              (leftLift T.σ (rotWord D₀ lo Y) (leftLift T.σ Rm ρ)))
            ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) •
          stationRow ML T mat A readers hreaders ρ (D₀.toMirrors eD)
            (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.1)
            (tw₁ ++ (rotTselM D₀ lo hdual Y
              (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1) ++ tw₃))
            (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ∧
      (stationRow ML T mat A readers hreaders ρ (D₀.toMirrors (rotTermE D₀ lo hdual Lm Rm Y eD))
          (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ) (tw₁ ++ tw₃)
          (by rw [tsel_letters_append, h₁, h₃]; rfl) c ≠ 0 ↔
        capConst ML K hreaders (leftLift T.σ Rm ρ) (Y.map lo).reverse
            (T.selWord readers hreaders (rotTselM D₀ lo hdual Y
              (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1))
              (leftLift T.σ (rotWord D₀ lo Y) (leftLift T.σ Rm ρ)))
            ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) ≠ 0 ∧
          stationRow ML T mat A readers hreaders ρ (D₀.toMirrors eD)
            (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.1)
            (tw₁ ++ (rotTselM D₀ lo hdual Y
              (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1) ++ tw₃))
            (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ≠ 0) ∧
      (LegsAgree K (leftLift T.σ Rm ρ) (Y.map lo).reverse
          (T.selWord readers hreaders (rotTselM D₀ lo hdual Y
            (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1))
            (leftLift T.σ (rotWord D₀ lo Y) (leftLift T.σ Rm ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) →
        capConst ML K hreaders (leftLift T.σ Rm ρ) (Y.map lo).reverse
            (T.selWord readers hreaders (rotTselM D₀ lo hdual Y
              (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1))
              (leftLift T.σ (rotWord D₀ lo Y) (leftLift T.σ Rm ρ)))
            ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ Rm ρ)) c).getD c) ≠ 0) := by
  have hbw : rotWord D₀ lo Y = bendWord K (Y.map lo).reverse :=
    (rotWord_eq D₀ lo Y).trans (bendWord_reverse_map K lo (fun x => by rw [hKd, hdual]) Y).symm
  have hC' : CapChainVal laws T mat A readers hreaders act ((Y.map lo).reverse).length
      (D₀.toMirrors (rotCapE D₀ lo hdual Y)) (rotTselM D₀ lo hdual Y) := by
    rw [List.length_reverse, List.length_map]
    exact capChain_rotE D₀ lo hdual K hKd hKcap hA hT Y
  obtain ⟨hg, heq⟩ := stationRow_chainExp K ML hcl hA hT ρ (Y.map lo).reverse hbw (D₀.toMirrors eD)
    (D₀.toMirrors (leafIdent D₀.signature Lm)) (D₀.toMirrors (rotCapE D₀ lo hdual Y))
    (D₀.toMirrors (leafIdent D₀.signature Rm)) (rotTselM D₀ lo hdual Y) hC' _ hc
    (idleReduction_mapSig_leafIdent D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ _)
    (idleReduction_mapSig_leafIdent D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ _) tw₁ tw₃ h₁ h₃ hl c
  refine ⟨hg, heq, ?_, capConst_ne_zero_of_legsAgree K ML hcl ρ (Y.map lo).reverse hbw _ tw₃ hg h₃
    (fun a ha => hl a (List.mem_append_right _ ha)) c⟩
  erw [heq, smul_ne_zero_iff]
  exact Iff.rfl

end Rotate

/-! ## The expansion of the cap of the leaf ports of a string -/

section Expansion

variable {n : ℕ} {S : CouponSignature n} {X : SymPlGH.Record.Direct.CompressedExpansion S} {ws₀ : WordProgram}

/-- The expansion of a juxtaposition, from the expansions of its factors. -/
theorem expandVars_tensor_of_parts {f g : CExpr S} {u v u' v' : List (Fin n)}
    {e : Expr S u v} {e' : Expr S u' v'} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws₀ f = some (⟨u, v, e⟩, pf)) (hg : CExpr.expandVars X ws₀ g = some (⟨u', v', e'⟩, pg)) :
    CExpr.expandVars X ws₀ (.tensor f g) =
      some (⟨u ++ u', v ++ v', Expr.tensor e e'⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) := by
  simp only [CExpr.expandVars, hf, hg]

/-- The expansion of a composite, from the expansions of its factors on equal words. -/
theorem expandVars_comp_of_parts {f g : CExpr S} {u v v' w : List (Fin n)}
    {e : Expr S u v} {e' : Expr S v' w} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws₀ f = some (⟨u, v, e⟩, pf)) (hg : CExpr.expandVars X ws₀ g = some (⟨v', w, e'⟩, pg))
    (h : v' = v) :
    CExpr.expandVars X ws₀ (.comp f g) =
      some (⟨u, w, Expr.comp e (castSource h e')⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) := by
  simp only [CExpr.expandVars, hf, hg, dite_eq_left_of_eq_true (eq_true h)]

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (hdual : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
  (hcap : ∀ w, P.X.cap w = some (readCap P.X.letterOf (letterCapOf P.X.letterOf hdual) w))

omit ws in
theorem expandVars_identity_word (ws : WordProgram) (p : ℕ × Bool) {v : Word} (hv : portWordAt ws p = v) :
    CExpr.expandVars P.X ws (.identity p) =
      some (⟨v.map P.X.letterOf, v.map P.X.letterOf, Expr.id (v.map P.X.letterOf)⟩, []) := by
  subst v
  rfl

/-- The identities of the dual leaf ports of a listed string expand to a product of identities. -/
theorem expandVars_idPorts_dualLeaves : ∀ l : Word, Cat.Listed l →
    CExpr.expandVars P.X (Cat.plusProgram ws) (Cat.idPorts ws (l.map fun a => (Cat.leafAddr ws a, true))) =
      some (⟨(l.map dualLetter).map P.X.letterOf, (l.map dualLetter).map P.X.letterOf,
        leafIdent P.R.signature ((l.map dualLetter).map P.X.letterOf)⟩, [])
  | [], _ => expandVars_identity_word (Cat.plusProgram ws) (Cat.emptyAddr ws, false) (v := [])
      (by simp [portWordAt, Cat.word_emptyAddr ws])
  | [a], hl => expandVars_identity_word (Cat.plusProgram ws) (Cat.leafAddr ws a, true) (v := [dualLetter a])
      (by simp [portWordAt, Cat.word_leafAddr ws a (hl a (by simp)), WordNode.dualWord, dualLetter])
  | a :: b :: l, hl => by
      have ih := expandVars_idPorts_dualLeaves (b :: l) (fun x h => hl x (List.mem_cons_of_mem _ h))
      have hf := expandVars_identity_word (P := P) (Cat.plusProgram ws) (Cat.leafAddr ws a, true) (v := [dualLetter a])
        (by simp [portWordAt, Cat.word_leafAddr ws a (hl a (by simp)), WordNode.dualWord, dualLetter])
      exact expandVars_tensor_of_parts hf ih

theorem dualPorts_leafPorts (Y : Word) :
    dualPorts (leafPorts Cat ws Y) = Y.reverse.map fun a => (Cat.leafAddr ws a, true) := by
  simp [dualPorts, leafPorts, List.map_reverse, Function.comp_def]

theorem reverse_map_dualLetter (Y : Word) : Y.reverse.map dualLetter = WordNode.dualWord Y := by
  simp [WordNode.dualWord, List.map_reverse]

include hcap in
/-- The cap of the leaf port of one letter expands to the read cap of the letter. -/
theorem expandVars_cap_leaf (x : Letter) (hx : x ∈ Cat.letters) :
    CExpr.expandVars P.X (Cat.plusProgram ws) (.cap (Cat.leafAddr ws x, false)) =
      some (⟨(WordNode.dualWord [x] ++ [x]).map P.X.letterOf, [], readCap P.X.letterOf
        (letterCapOf P.X.letterOf hdual) [x]⟩, []) := by
  have hp : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws x, false) = [x] := by
    simp [portWordAt, Cat.word_leafAddr ws x hx]
  rw [CExpr.expandVars, hcap, hp]
  rfl

include hcap in
/-- **The cap of the leaf ports of a listed string expands to the expanded pairing of its rotation.** -/
theorem expandVars_capPorts_leaf : ∀ Y : Word, Cat.Listed Y →
    ∃ ps, CExpr.expandVars P.X (Cat.plusProgram ws) (Cat.capPorts ws (leafPorts Cat ws Y)) =
      some (⟨rotWord P.R P.X.letterOf Y, [], rotCapE P.R P.X.letterOf hdual Y⟩, ps)
  | [], _ => ⟨[], expandVars_identity_word (Cat.plusProgram ws) (Cat.emptyAddr ws, false) (v := [])
      (by simp [portWordAt, Cat.word_emptyAddr ws])⟩
  | [x], hY => ⟨[], expandVars_cap_leaf Cat ws hdual hcap x (hY x (by simp))⟩
  | x :: y :: Y, hY => by
      obtain ⟨ps, IH⟩ := expandVars_capPorts_leaf (y :: Y) (fun a h => hY a (List.mem_cons_of_mem _ h))
      have hL : Cat.Listed (y :: Y) := fun a h => hY a (List.mem_cons_of_mem _ h)
      have h1 := expandVars_idPorts_dualLeaves Cat ws (y :: Y).reverse (fun a h => hL a (List.mem_reverse.mp h))
      rw [← dualPorts_leafPorts, reverse_map_dualLetter] at h1
      have h3 : CExpr.expandVars P.X (Cat.plusProgram ws) (Cat.idPorts ws (leafPorts Cat ws (y :: Y))) = _ :=
        expandVars_flatten_ident Cat ws (y :: Y) hL
      exact ⟨_, expandVars_comp_of_parts (expandVars_tensor_of_parts h1 (expandVars_tensor_of_parts
        (expandVars_cap_leaf Cat ws hdual hcap x (hY x (by simp))) h3)) IH (rotWord_mid P.R P.X.letterOf y Y)⟩

include hcap in
/-- **The expansion of a term followed by the pairing of a rotation**: the expansion of the term `cD`, followed by the
products of identities of the listed strings `Lw`, `Rw` around the expanded pairing of the rotation of the listed
string `Y`. -/
theorem expandVars_rotatePairing (cD : CExpr P.R.signature) (Lw Y Rw : Word) (hL : Cat.Listed Lw)
    (hY : Cat.Listed Y) (hR : Cat.Listed Rw) {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (he : CExpr.expandVars P.X (Cat.plusProgram ws)
      (.comp cD (.tensor (flatten Cat ws (.ident Lw)) (.tensor (Cat.capPorts ws (leafPorts Cat ws Y))
        (flatten Cat ws (.ident Rw))))) = some (E, ps)) :
    ∃ (u : List (Fin P.R.letters))
      (eD : Expr P.R.signature u (Lw.map P.X.letterOf ++ (rotWord P.R P.X.letterOf Y ++ Rw.map P.X.letterOf)))
      (pD : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) cD = some (⟨u, _, eD⟩, pD) ∧
      E = ⟨u, _, rotTermE P.R P.X.letterOf hdual (Lw.map P.X.letterOf) (Rw.map P.X.letterOf) Y eD⟩ := by
  obtain ⟨u, v₀, w₀, eD, eP, pD, pP, hD, hP, hE, -⟩ := expandVars_comp_inv he
  obtain ⟨ua, va, ub, vb, eL, eT, pL, pT, hL', hT', hE₂, -⟩ := expandVars_tensor_inv hP
  obtain ⟨uc, vc, ud, vd, eC, eR, pC, pR, hC', hR', hE₃, -⟩ := expandVars_tensor_inv hT'
  obtain ⟨psY, hYe⟩ := expandVars_capPorts_leaf Cat ws hdual hcap Y hY
  rw [expandVars_flatten_ident Cat ws Lw hL] at hL'
  rw [expandVars_flatten_ident Cat ws Rw hR] at hR'
  rw [hYe] at hC'
  simp only [Option.some.injEq, Prod.mk.injEq] at hL' hR' hC'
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
