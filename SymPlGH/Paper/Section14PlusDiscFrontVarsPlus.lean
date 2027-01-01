module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsCaps
public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Paper.Section14PlusExpandAt

/-!
# The coordinates of the fronts of the discs of an expanded disc (proof of Lemma 14.36)

For a disc `Δ` of parts whose term expands to a closed expression `E`, the coordinates of the readers of a pairing of
the family are read off `E`: the pairing at the position `p` stands at the coordinate `offAt E p` of `E`, its paired disc
has `subArity E (p ++ [compL])` labels, and the readers of a closing (a cap of a port) or of a rotation (the cap of the
leaves of a string) follow (`plusCapV`). With these coordinates the readers at the coordinates of the front of every disc
of the pruned family are the letters of its front at their lifts (`plus_frontVarsOf_kinds`).

* `offAt`, `subArity`, `DiscAt.offAt_append`: the coordinate and the number of labels of the subexpression at a
  position;
* `wordPerm_append_dualWord`: a word followed by its dual has trivial permutation;
* `plusCapV`: **the coordinates of the readers of the pairings of the family**;
* `plusCapKinds`: the readers of every pairing are the letters of `Y Y^∨` at their lifts;
* `plus_frontVarsOf_kinds`: **the readers at the coordinates of the front of every disc of the pruned family are the
  letters of its front at their lifts**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Record.Direct (readsOn readsSlots readCap wordCap letterCapOf Letter Word dualLetter castSource
  portWordAt CExpr WordProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The coordinate of a position -/

section Offsets

variable {n : ℕ} {S : CouponSignature n}

/-- **The coordinate of the subexpression at a position** among the labels of an expression (`0` where there is none). -/
def offAt : ∀ {u v : List (Fin n)}, Expr S u v → List Step → ℕ
  | _, _, _, [] => 0
  | _, _, Expr.comp f _, Step.compL :: p => 1 + offAt f p
  | _, _, Expr.comp f g, Step.compR :: p => 1 + Expr.arity f + offAt g p
  | _, _, Expr.tensor f _, Step.tens_l :: p => 1 + offAt f p
  | _, _, Expr.tensor f g, Step.tens_r :: p => 1 + Expr.arity f + offAt g p
  | _, _, _, _ :: _ => 0

/-- **The number of labels of the subexpression at a position** (`0` where there is none). -/
def subArity : ∀ {u v : List (Fin n)}, Expr S u v → List Step → ℕ
  | _, _, e, [] => Expr.arity e
  | _, _, Expr.comp f _, Step.compL :: p => subArity f p
  | _, _, Expr.comp _ g, Step.compR :: p => subArity g p
  | _, _, Expr.tensor f _, Step.tens_l :: p => subArity f p
  | _, _, Expr.tensor _ g, Step.tens_r :: p => subArity g p
  | _, _, _, _ :: _ => 0

theorem offAt_nil {u v : List (Fin n)} (e : Expr S u v) : offAt e [] = 0 := by cases e <;> rfl

theorem subArity_nil {u v : List (Fin n)} (e : Expr S u v) : subArity e [] = Expr.arity e := by cases e <;> rfl

variable {H : Type} [Group H] {σ : Fin n → H} {G Z : Type} {readers : Fin n → ℕ}

/-- **Inside a disc at a position**, coordinates are shifted by the coordinate of the disc and numbers of labels are
those in the disc. -/
theorem DiscAt.offAt_append {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'}
    {r r' : H} {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step}
    {W : List (Fin n)} {o : ℕ} (h : DiscAt σ e' lab' r e lab p W o r') :
    ∀ q, offAt e (p ++ q) = o + offAt e' q ∧ subArity e (p ++ q) = subArity e' q := by
  induction h with
  | here r => intro q; simp
  | compL _ ih =>
      intro q; obtain ⟨h1, h2⟩ := ih q
      refine ⟨?_, ?_⟩
      · simp only [List.cons_append, offAt, h1]; omega
      · simp only [List.cons_append, subArity, h2]
  | compR _ ih =>
      intro q; obtain ⟨h1, h2⟩ := ih q
      refine ⟨?_, ?_⟩
      · simp only [List.cons_append, offAt, h1]; omega
      · simp only [List.cons_append, subArity, h2]
  | tensL _ ih =>
      intro q; obtain ⟨h1, h2⟩ := ih q
      refine ⟨?_, ?_⟩
      · simp only [List.cons_append, offAt, h1]; omega
      · simp only [List.cons_append, subArity, h2]
  | tensR _ ih =>
      intro q; obtain ⟨h1, h2⟩ := ih q
      refine ⟨?_, ?_⟩
      · simp only [List.cons_append, offAt, h1]; omega
      · simp only [List.cons_append, subArity, h2]

end Offsets

/-! ## A word followed by its dual -/

section Perm

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) (lo : Letter → Fin n)

/-- **A word followed by its dual has trivial permutation**, when the letter of a dual letter has the inverse
permutation. -/
theorem wordPerm_append_dualWord (hσ : ∀ a : Letter, σ (lo (a.1, !a.2)) = (σ (lo a))⁻¹) :
    ∀ w : Word, wordPerm σ ((w ++ WordNode.dualWord w).map lo) = 1
  | [] => by simp [WordNode.dualWord]
  | a :: w => by
      have ih := wordPerm_append_dualWord hσ w
      have hd : WordNode.dualWord (a :: w) = WordNode.dualWord w ++ [(a.1, !a.2)] := by simp [WordNode.dualWord]
      have e : ((a :: w) ++ WordNode.dualWord (a :: w)).map lo =
          lo a :: ((w ++ WordNode.dualWord w).map lo ++ [lo (a.1, !a.2)]) := by rw [hd]; simp
      rw [e, wordPerm_cons, wordPerm_append, ih]
      simp [hσ]

theorem leftLift_append_dualWord (hσ : ∀ a : Letter, σ (lo (a.1, !a.2)) = (σ (lo a))⁻¹) (w : Word) (ρ : H) :
    leftLift σ ((w ++ WordNode.dualWord w).map lo) ρ = ρ := by
  rw [leftLift, wordPerm_append_dualWord σ lo hσ w, inv_one, one_mul]

end Perm

/-! ## The coordinates of the readers of the pairings -/

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (hdual : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))

/-- **The coordinates of the readers of a pairing at the position `p`** of the closed expression `E`: for the cap of a
port (a closing), the read slots of the word of the port after the labels of the paired disc and of the identities of
`Lw`; otherwise (a rotation of the string `Y^∨`), the coordinates of the readers of the expanded pairing of the rotation
in the order of `rotTselM`. -/
def plusCapV {u v : List (Fin P.R.letters)} (E : Expr P.R.signature u v) (p : List Step) :
    Disc Letter (Section14Composite.Piece P) → List ℕ
  | .pairing _ Lw Y _ a =>
      match a.expr with
      | CExpr.cap q => (readsSlots ((WordNode.dualWord (portWordAt (Cat.plusProgram ws) q) ++
            portWordAt (Cat.plusProgram ws) q).map P.X.letterOf)).map
          (· + (subArity E (p ++ [Step.compL]) + Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) + 4 +
            offAt E p))
      | _ => (rotCoords P.R P.X.letterOf hdual (WordNode.dualWord Y)).map
          (· + (subArity E (p ++ [Step.compL]) + Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) + 3 +
            offAt E p))
  | _ => []

variable (hcap : ∀ w, P.X.cap w = some (readCap P.X.letterOf (letterCapOf P.X.letterOf hdual) w))
  {L' : ExactFieldPresentation} {RD : RecordDatum L'} {H : Type} [Group H] (TL : LiftedLetters RD P.R.letters H)

theorem KindShift.of_sigma {L' : ExactFieldPresentation} {RD' : RecordDatum L'} {n : ℕ} {H' : Type} [Group H']
    {TL' : LiftedLetters RD' n H'} {S : CouponSignature n} {r r' : H'} {u v : List (Fin n)} {e : Expr S u v} {o : ℕ}
    {x y : Σ u v, Expr S u v} (hxy : x = y) (h : KindShift TL' r e o r' x.2.2) : KindShift TL' r e o r' y.2.2 :=
  hxy ▸ h


theorem dualWord_dualWord_fv (w : Word) : WordNode.dualWord (WordNode.dualWord w) = w := by
  simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]

theorem leftLift_dualWord_append {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) (lo : Letter → Fin n)
    (hσ : ∀ a : Letter, σ (lo (a.1, !a.2)) = (σ (lo a))⁻¹) (w : Word) (ρ : H) :
    leftLift σ ((WordNode.dualWord w ++ w).map lo) ρ = ρ := by
  have := leftLift_append_dualWord σ lo hσ (WordNode.dualWord w) ρ
  rwa [dualWord_dualWord_fv] at this

variable {dimE : ℕ → ℕ}

include hcap in
set_option maxHeartbeats 1600000 in
/-- **The readers of the pairing of a closing are the letters of `Y Y^∨` at their lifts**, at `plusCapV`, from the left
lift past `Rw` of the right lift of the position of the pairing. -/
theorem plusCap_close_kinds (h : PieceHyps Cat ws dimE) {t : Term Letter (Section14Composite.Piece P)}
    (hd : PartsDen Cat ws t) (ht : t.Typed (plusKinds Cat ws)) {u v : List (Fin P.R.letters)}
    {E : Expr P.R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws t) = some (⟨u, v, E⟩, ps)) (r₀ : H)
    {p : List Step} {d : Disc Letter (Section14Composite.Piece P)} {Lw Y Rw : Word} {a : Section14Composite.Piece P}
    (hs : t.sub p = some ((Disc.pairing d Lw Y Rw a).term (plusKinds Cat ws)))
    (hvp : (Disc.pairing d Lw Y Rw a).Valid (plusKinds Cat ws)) (hL : Cat.Listed Lw) (hR : Cat.Listed Rw)
    {q : ℕ × Bool} (hq : a.expr = CExpr.cap q) :
    (plusCapV Cat ws hdual E p (.pairing d Lw Y Rw a)).length = (Y ++ dualStr (plusKinds Cat ws) Y).length ∧
    FrontKinds TL E r₀ (leftLift TL.σ (Rw.map P.X.letterOf) (plusRho (plusKinds Cat ws) TL.σ P.X.letterOf t r₀ p))
      ((Y ++ dualStr (plusKinds Cat ws) Y).map P.X.letterOf) (plusCapV Cat ws hdual E p (.pairing d Lw Y Rw a)) := by
  obtain ⟨u', v', e', ps', W, o, lab', he', hD⟩ := exists_discAt Cat ws TL.σ (G := Unit) (readers := fun _ => 0)
    (Z := Empty) p t _ hs r₀ E ps (fun z => z.elim) hE
  have hρ : leftLift TL.σ W r₀ = plusRho (plusKinds Cat ws) TL.σ P.X.letterOf t r₀ p :=
    discAt_leftLift_pathOffset TL.σ h hs hd ht r₀ hE hD
  have hflat : flatten Cat ws ((Disc.pairing d Lw Y Rw a).term (plusKinds Cat ws)) =
      .comp (flatten Cat ws (d.term (plusKinds Cat ws)))
        (.tensor (flatten Cat ws (.ident Lw)) (.tensor (CExpr.cap q) (flatten Cat ws (.ident Rw)))) := by
    simp [Disc.term, flatten, hq]
  rw [hflat] at he'
  obtain ⟨uD, eD, pD, hD', hsig⟩ := expandVars_closePairing Cat ws hdual hcap _ Lw Rw hL hR q he'
  have hks := KindShift.of_sigma hsig (hD.kindShift (TL := TL))
  have hkinds := closeTermE_capKinds P.R P.X.letterOf hdual TL E r₀ (leftLift TL.σ W r₀) _ _ _ eD o hks
  have hsa : subArity e' [Step.compL] = Expr.arity eD := by
    have := congrArg (fun x : Σ u v, Expr P.R.signature u v => subArity x.2.2 [Step.compL]) hsig
    simpa [subArity] using this
  have hoff := hD.offAt_append [Step.compL]
  have hoff0 := hD.offAt_append []
  simp only [List.append_nil, offAt_nil, Nat.add_zero] at hoff0
  -- the word of the cap is the word `Y Y^∨`
  have hsd : t.sub (p ++ [Step.compL]) = some (d.term (plusKinds Cat ws)) := by
    rw [sub_path hs]; simp [Disc.term, Term.sub]
  have htd := Disc.term_typed (plusKinds Cat ws) d hvp.1
  have hdt := (expandVars_tgt_eq h (partsDen_at_sub hd hsd) htd.1 hD').2
  rw [htd.2.2, hvp.2.1] at hdt
  have hword : (Y ++ dualStr (plusKinds Cat ws) Y).map P.X.letterOf =
      (WordNode.dualWord (portWordAt (Cat.plusProgram ws) q) ++ portWordAt (Cat.plusProgram ws) q).map
        P.X.letterOf := by
    simp only [List.map_append, List.append_assoc] at hdt
    have h1 := List.append_cancel_left hdt
    simp only [← List.append_assoc] at h1
    have h2 := List.append_cancel_right h1
    simpa [List.map_append] using h2.symm
  have hcoords : plusCapV Cat ws hdual E p (.pairing d Lw Y Rw a) =
      closeCoords P.R P.X.letterOf (Lw.map P.X.letterOf) (Rw.map P.X.letterOf) (portWordAt (Cat.plusProgram ws) q)
        eD o := by
    simp only [plusCapV, hq, closeCoords]
    rw [hoff.2, hsa, hoff0.1]
  rw [hcoords]
  refine ⟨?_, ?_⟩
  · unfold closeCoords
    rw [List.length_map, length_readsSlots', ← hword, List.length_map]
  · rw [← hρ, hword]
    exact hkinds

include hcap in
set_option maxHeartbeats 1600000 in
/-- **The readers of the pairing of a rotation are the letters of `Y Y^∨` at their lifts**, at `plusCapV`, from the left
lift past `Rw` of the right lift of the position of the pairing: the pairing is the cap of the leaves of the string
`Y^∨`. -/
theorem plusCap_rotate_kinds (hσ : ∀ a : Letter, TL.σ (P.X.letterOf (a.1, !a.2)) = (TL.σ (P.X.letterOf a))⁻¹)
    (h : PieceHyps Cat ws dimE) {t : Term Letter (Section14Composite.Piece P)}
    (hd : PartsDen Cat ws t) (ht : t.Typed (plusKinds Cat ws)) {u v : List (Fin P.R.letters)}
    {E : Expr P.R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws t) = some (⟨u, v, E⟩, ps)) (r₀ : H)
    {p : List Step} {d : Disc Letter (Section14Composite.Piece P)} {Lw Y Rw : Word} {a : Section14Composite.Piece P}
    (hs : t.sub p = some ((Disc.pairing d Lw Y Rw a).term (plusKinds Cat ws)))
    (hL : Cat.Listed Lw) (hR : Cat.Listed Rw) (hY : Cat.Listed (WordNode.dualWord Y))
    (hq : a.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y))) (hne : ∀ q, a.expr ≠ CExpr.cap q) :
    (plusCapV Cat ws hdual E p (.pairing d Lw Y Rw a)).length = (Y ++ dualStr (plusKinds Cat ws) Y).length ∧
    FrontKinds TL E r₀ (leftLift TL.σ (Rw.map P.X.letterOf) (plusRho (plusKinds Cat ws) TL.σ P.X.letterOf t r₀ p))
      ((Y ++ dualStr (plusKinds Cat ws) Y).map P.X.letterOf) (plusCapV Cat ws hdual E p (.pairing d Lw Y Rw a)) := by
  obtain ⟨u', v', e', ps', W, o, lab', he', hD⟩ := exists_discAt Cat ws TL.σ (G := Unit) (readers := fun _ => 0)
    (Z := Empty) p t _ hs r₀ E ps (fun z => z.elim) hE
  have hρ : leftLift TL.σ W r₀ = plusRho (plusKinds Cat ws) TL.σ P.X.letterOf t r₀ p :=
    discAt_leftLift_pathOffset TL.σ h hs hd ht r₀ hE hD
  have hflat : flatten Cat ws ((Disc.pairing d Lw Y Rw a).term (plusKinds Cat ws)) =
      .comp (flatten Cat ws (d.term (plusKinds Cat ws)))
        (.tensor (flatten Cat ws (.ident Lw)) (.tensor (Cat.capPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y)))
          (flatten Cat ws (.ident Rw)))) := by
    simp [Disc.term, flatten, hq]
  rw [hflat] at he'
  obtain ⟨uD, eD, pD, hD', hsig⟩ := expandVars_rotatePairing Cat ws hdual hcap _ Lw (WordNode.dualWord Y) Rw hL hY hR he'
  have hks := KindShift.of_sigma hsig (hD.kindShift (TL := TL))
  have hperm : ∀ (x : Letter) (ρ : H), leftLift TL.σ ((WordNode.dualWord [x] ++ [x]).map P.X.letterOf) ρ = ρ :=
    fun x ρ => leftLift_dualWord_append TL.σ P.X.letterOf hσ [x] ρ
  have hkinds := rotTermE_capKinds P.R P.X.letterOf hdual TL hperm E r₀ (leftLift TL.σ W r₀) _ _ _ eD o hks
  have hsa : subArity e' [Step.compL] = Expr.arity eD := by
    have := congrArg (fun x : Σ u v, Expr P.R.signature u v => subArity x.2.2 [Step.compL]) hsig
    simpa [subArity] using this
  have hoff := hD.offAt_append [Step.compL]
  have hoff0 := hD.offAt_append []
  simp only [List.append_nil, offAt_nil, Nat.add_zero] at hoff0
  have hword : (Y ++ dualStr (plusKinds Cat ws) Y).map P.X.letterOf =
      rotWord P.R P.X.letterOf (WordNode.dualWord Y) := by
    rw [rotWord_eq, dualWord_dualWord_fv, dualStr_eq]
  have hcoords : plusCapV Cat ws hdual E p (.pairing d Lw Y Rw a) =
      rotTermCoords P.R P.X.letterOf hdual (Lw.map P.X.letterOf) (Rw.map P.X.letterOf) (WordNode.dualWord Y) eD o := by
    simp only [plusCapV, rotTermCoords]
    rw [hoff.2, hsa, hoff0.1]
  rw [hcoords]
  refine ⟨?_, ?_⟩
  · unfold rotTermCoords
    rw [List.length_map, length_rotCoords, dualStr_eq]
    simp [WordNode.dualWord]; omega
  · rw [← hρ, hword]
    exact hkinds

/-- **The pairings of a disc of parts**: every pairing of the family has listed outer strings and is either the cap of
a port (a closing) or the cap of the leaves of the string `Y^∨` (a rotation). -/
def PlusPairings (Δ : Disc Letter (Section14Composite.Piece P)) : Prop :=
  ∀ e ∈ Δ.family, ∀ (d : Disc Letter (Section14Composite.Piece P)) (Lw Y Rw : Word) (a : Section14Composite.Piece P),
    e.1 = .pairing d Lw Y Rw a → Cat.Listed Lw ∧ Cat.Listed Rw ∧
      ((∃ q, a.expr = CExpr.cap q) ∨
        ((∀ q, a.expr ≠ CExpr.cap q) ∧ a.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y)) ∧
          Cat.Listed (WordNode.dualWord Y)))

include hcap in
/-- **The readers of every pairing of a disc of parts are the letters of `Y Y^∨` at their lifts**, at `plusCapV`. -/
theorem plusCapKinds (hσ : ∀ a : Letter, TL.σ (P.X.letterOf (a.1, !a.2)) = (TL.σ (P.X.letterOf a))⁻¹)
    (h : PieceHyps Cat ws dimE) {Δ : Disc Letter (Section14Composite.Piece P)} (hv : Δ.Valid (plusKinds Cat ws))
    (hd : PartsDen Cat ws (Δ.term (plusKinds Cat ws))) (hp : PlusPairings Cat ws Δ) {u v : List (Fin P.R.letters)}
    {E : Expr P.R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (⟨u, v, E⟩, ps))
    (r₀ : H) :
    CapKinds TL E r₀ (plusKinds Cat ws) P.X.letterOf (Δ.term (plusKinds Cat ws)) (plusCapV Cat ws hdual E) [] Δ := by
  intro e he d Lw Y Rw a hx
  obtain ⟨hs, hve⟩ := Disc.family_sub (plusKinds Cat ws) Δ hv e he
  rw [hx] at hs hve
  have ht := (Disc.term_typed (plusKinds Cat ws) Δ hv).1
  obtain ⟨hL, hR, hk⟩ := hp e he d Lw Y Rw a hx
  simp only [List.nil_append, hx]
  have hperm : ∀ ρ : H, leftLift TL.σ ((Y ++ dualStr (plusKinds Cat ws) Y).map P.X.letterOf) ρ = ρ := by
    intro ρ; rw [dualStr_eq]; exact leftLift_append_dualWord TL.σ P.X.letterOf hσ Y ρ
  rcases hk with ⟨q, hq⟩ | ⟨hne, hq, hY⟩
  · obtain ⟨h1, h2⟩ := plusCap_close_kinds Cat ws hdual hcap TL h hd ht hE r₀ hs hve hL hR hq
    exact ⟨h1, h2, hperm⟩
  · obtain ⟨h1, h2⟩ := plusCap_rotate_kinds Cat ws hdual hcap TL hσ h hd ht hE r₀ hs hL hR hY hq hne
    exact ⟨h1, h2, hperm⟩

include hcap in
/-- **The readers at the coordinates of the front of every disc of the pruned family are the letters of its front at
their lifts** (Lemma 13.17, in the proof of Lemma 14.36): for a valid disc of parts `Δ` with empty front, whose parts
denote values and whose pairings are closings or rotations, with its term expanded to the closed expression `E`, every
entry of `frontVarsOf` with the coordinates `plusCapV` of the readers of the pairings lists, at the position of a disc of
the pruned family, coordinates whose readers, read at `r₀`, are the letters of the front of the disc at their lifts from
the right lift of the position. -/
theorem plus_frontVarsOf_kinds (hσ : ∀ a : Letter, TL.σ (P.X.letterOf (a.1, !a.2)) = (TL.σ (P.X.letterOf a))⁻¹)
    (h : PieceHyps Cat ws dimE) (leaf : Disc Letter (Section14Composite.Piece P) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece P)} (hv : Δ.Valid (plusKinds Cat ws))
    (hfront : Δ.front (plusKinds Cat ws) = []) (hd : PartsDen Cat ws (Δ.term (plusKinds Cat ws)))
    (hp : PlusPairings Cat ws Δ) {u v : List (Fin P.R.letters)} {E : Expr P.R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (⟨u, v, E⟩, ps))
    (r₀ : H) :
    List.Forall₂ (fun e d => FrontKinds TL E r₀
        (plusRho (plusKinds Cat ws) TL.σ P.X.letterOf (Δ.term (plusKinds Cat ws)) r₀ e.1)
        ((d.1.front (plusKinds Cat ws)).map P.X.letterOf) e.2)
      (frontVarsOf List.length leaf (plusCapV Cat ws hdual E) [] [] Δ) (discPrunedFamily leaf Δ) :=
  frontVarsOf_kinds leaf Δ hv hfront (plusCapKinds Cat ws hdual hcap TL hσ h hv hd hp hE r₀)

end Plus

end SymPlGH.Paper.Section14Record
