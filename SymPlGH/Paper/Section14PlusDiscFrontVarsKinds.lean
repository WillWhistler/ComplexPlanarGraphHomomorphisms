module

public import SymPlGH.Paper.Section14PlusDiscFrontVars
public import SymPlGH.Paper.Section14PlusFoldEnvStations
public import SymPlGH.Evaluation.Odd.Record.LegCopies

/-!
# The readers at the coordinates of the fronts (proof of Lemma 14.36)

The numbers at which a disc of the pruned family is read are the labels of the expanded text at the coordinates of its
front (`frontVarsOf`). For these to be numbers of runs, the label at the coordinate of the `m`-th letter of the front must
be a reader of the typed letter of that letter at its lift: the letter at the left lift past the letters after it, from
the right lift of the disc (Lemma 13.17). The right lift of the disc at a position is the right offset of the position
(`pathOffset` of `termStepLift`). This holds for all discs of the pruned family once it holds for the readers of every
pairing: the constructions (C1), (C2) and the wires bent into the front pass parts of the front on at the right lift of
the part, and a pairing inserts the readers of its pairing, whose word has trivial permutation.

* `FrontKinds`: the readers at a list of coordinates are the letters of a word at their lifts;
* `frontKinds_append`, `frontKinds_take`, `FrontKinds.length_le`: a joined word splits, only the first coordinates are
  read, and there are at least as many coordinates as letters;
* `plusRho`, `plusRho_append_of_ne`, `plusRho_append_tens_l`: the right lift of a position, one step down;
* `frontVarsOf_kinds`: **the readers at the coordinates of the front of every disc of the pruned family are the letters
  of its front at their lifts**, when the readers of every pairing of the family are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Readers at coordinates -/

section Kinds

variable {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n} {u v : List (Fin n)} (E : Expr S u v) (r₀ : H)

/-- **The readers at a list of coordinates are the letters of a word at their lifts**: read at the lift `r₀`, the label
of the expression at the coordinate `fv[m]` is a reader of the typed letter of the `m`-th letter of the word, at the left
lift past the letters after it from the right lift `ρ`. -/
def FrontKinds (ρ : H) : List (Fin n) → List ℕ → Prop
  | [], _ => True
  | b :: w, fv => fv.getD 0 0 < Expr.arity E ∧
      TL.kindAt r₀ E (fv.getD 0 0) = .reader (TL.lo (leftLift TL.σ [b] (leftLift TL.σ w ρ)) b) ∧
      FrontKinds ρ w fv.tail

/-- The label at the first coordinate of an expression is a slot permutation. -/
theorem kindAt_zero {u v : List (Fin n)} (e : Expr S u v) (ρ : H) : TL.kindAt ρ e 0 = .perm := by
  cases e <;> rfl

variable {TL E r₀}

/-- **There are at least as many coordinates as letters.** -/
theorem FrontKinds.length_le {ρ : H} : ∀ {ls : List (Fin n)} {fv : List ℕ}, FrontKinds TL E r₀ ρ ls fv →
    ls.length ≤ fv.length
  | [], _, _ => Nat.zero_le _
  | b :: w, [], h => by
      have hk := h.2.1
      simp only [List.getD_nil, kindAt_zero] at hk
      exact absurd hk (by simp)
  | b :: w, j :: fv, h => by
      have := FrontKinds.length_le (ls := w) (fv := fv) h.2.2
      simp; omega

/-- **Only the first coordinates are read.** -/
theorem frontKinds_take {ρ : H} : ∀ (ls : List (Fin n)) (fv : List ℕ),
    FrontKinds TL E r₀ ρ ls (fv.take ls.length) ↔ FrontKinds TL E r₀ ρ ls fv
  | [], _ => Iff.rfl
  | b :: w, [] => Iff.rfl
  | b :: w, j :: fv => by
      simp only [List.length_cons, List.take_succ_cons, FrontKinds, List.getD_cons_zero, List.tail_cons]
      rw [frontKinds_take w fv]

/-- **A joined word splits**: the first part is read at the first coordinates from the left lift past the second part,
the second part at the remaining coordinates. -/
theorem frontKinds_append {ρ : H} : ∀ (v w : List (Fin n)) (fv : List ℕ),
    FrontKinds TL E r₀ ρ (v ++ w) fv ↔
      FrontKinds TL E r₀ (leftLift TL.σ w ρ) v fv ∧ FrontKinds TL E r₀ ρ w (fv.drop v.length)
  | [], w, fv => by simp [FrontKinds]
  | b :: v, w, fv => by
      simp only [List.cons_append, FrontKinds, List.length_cons]
      rw [frontKinds_append v w fv.tail, leftLift_append,
        show fv.drop (v.length + 1) = fv.tail.drop v.length by cases fv <;> simp]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

theorem frontKinds_congr_lift {ρ ρ' : H} (h : ρ = ρ') {ls : List (Fin n)} {fv : List ℕ} :
    FrontKinds TL E r₀ ρ ls fv ↔ FrontKinds TL E r₀ ρ' ls fv := by subst h; rfl

end Kinds

/-! ## The right lift of a position -/

section Rho

variable {W A : Type} (K : Kinds W A) {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) (lo : W → Fin n)
  (t : Term W A) (r₀ : H)

/-- **The right lift of the position `p`** of the term `t` read at the right lift `r₀`: its right offset times `r₀`. -/
def plusRho (p : List Step) : H := pathOffset (termStepLift K σ lo t) p * r₀

theorem termStepLift_append_of_ne (p : List Step) {st : Step} (hst : st ≠ Step.tens_l) :
    termStepLift K σ lo t (p ++ [st]) = 1 := by
  unfold termStepLift
  rw [List.getLast?_append, List.getLast?_singleton]
  cases st <;> first | exact absurd rfl hst | rfl

/-- One step down, not into the left factor of a tensor product, the right lift does not change. -/
theorem plusRho_append_of_ne (p : List Step) {st : Step} (hst : st ≠ Step.tens_l) :
    plusRho K σ lo t r₀ (p ++ [st]) = plusRho K σ lo t r₀ p := by
  unfold plusRho
  rw [pathOffset_append, termStepLift_append_of_ne K σ lo t p hst, one_mul]

/-- Into the left factor of a tensor product, the right lift is the left lift past the target of the right factor. -/
theorem plusRho_append_tens_l (p : List Step) {g : Term W A} (hg : t.sub (p ++ [Step.tens_r]) = some g) :
    plusRho K σ lo t r₀ (p ++ [Step.tens_l]) = leftLift σ ((Term.tgt K g).map lo) (plusRho K σ lo t r₀ p) := by
  unfold plusRho
  rw [pathOffset_append, mul_assoc, termStepLift_tens_l K σ lo t p hg]

end Rho

/-! ## The readers at the coordinates of the fronts of the pruned family -/

section Family

variable {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n} {u v : List (Fin n)} (E : Expr S u v) (r₀ : H)
  {W A : Type} (K : Kinds W A) (lo : W → Fin n) (t : Term W A) (leaf : Disc W A → Bool)
  (capV : List Step → Disc W A → List ℕ)

/-- **The readers of the pairings of a disc at the position `p`**: at every pairing of its family, the readers at the
coordinates `capV` of its position are the letters of `Y Y^∨` at their lifts, as many as these letters, from the left
lift past `R` of the right lift of the pairing, and the word `Y Y^∨` has trivial permutation. -/
def CapKinds (p : List Step) (δ : Disc W A) : Prop :=
  ∀ e ∈ δ.family, ∀ (d : Disc W A) (Lw Y R : List W) (a : A), e.1 = .pairing d Lw Y R a →
    (capV (p ++ e.2) e.1).length = (Y ++ dualStr K Y).length ∧
    FrontKinds TL E r₀ (leftLift TL.σ (R.map lo) (plusRho K TL.σ lo t r₀ (p ++ e.2))) ((Y ++ dualStr K Y).map lo)
      (capV (p ++ e.2) e.1) ∧
    ∀ ρ : H, leftLift TL.σ ((Y ++ dualStr K Y).map lo) ρ = ρ

/-- The readers of the pairings of the discs of a construction (C1). -/
def BodyCapKinds (p : List Step) (b : Body W A) : Prop :=
  ∀ e ∈ b.family, ∀ (d : Disc W A) (Lw Y R : List W) (a : A), e.1 = .pairing d Lw Y R a →
    (capV (p ++ e.2) e.1).length = (Y ++ dualStr K Y).length ∧
    FrontKinds TL E r₀ (leftLift TL.σ (R.map lo) (plusRho K TL.σ lo t r₀ (p ++ e.2))) ((Y ++ dualStr K Y).map lo)
      (capV (p ++ e.2) e.1) ∧
    ∀ ρ : H, leftLift TL.σ ((Y ++ dualStr K Y).map lo) ρ = ρ

variable {TL E r₀ K lo t capV}

theorem capKinds_of_sub {p p' : List Step} {δ δ' : Disc W A} (q : List Step) (hp : p' = p ++ q)
    (hsub : ∀ e ∈ δ'.family, (e.1, q ++ e.2) ∈ δ.family) (h : CapKinds TL E r₀ K lo t capV p δ) :
    CapKinds TL E r₀ K lo t capV p' δ' := by
  intro e he d Lw Y R a hx
  have := h _ (hsub e he) d Lw Y R a hx
  subst hp
  simpa [List.append_assoc] using this

theorem sub_path {p q : List Step} {δt : Term W A} (hsub : t.sub p = some δt) :
    t.sub (p ++ q) = δt.sub q := Term.sub_append t p q δt hsub

mutual
/-- **The readers at the coordinates of the front of every disc of the pruned family are the letters of its front at
their lifts**, inside a disc at the position `p` of `t` whose front is read at `fr`, when the readers of every pairing
are. -/
theorem frontVarsOf_kinds_at : ∀ (p : List Step) (fr : List ℕ) (δ : Disc W A), t.sub p = some (δ.term K) →
    δ.Valid K → CapKinds TL E r₀ K lo t capV p δ →
    FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ p) ((δ.front K).map lo) fr →
    List.Forall₂ (fun e d => FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ e.1) ((d.1.front K).map lo) e.2)
      (frontVarsOf List.length leaf capV p fr δ) (discPrunedFamily leaf δ)
  | p, fr, .local q none b, hsub, hv, hc, hfr => by
      have hfl : dFrontLen (A := A) List.length (.local q none b) = (Body.front K b).length := by
        rw [dFrontLen_length K]; rfl
      have hhead : FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ p) ((Body.front K b).map lo)
          (fr.take (bFrontLen List.length b)) := by
        rw [bFrontLen_length K, ← List.length_map (f := lo), frontKinds_take]; exact hfr
      refine List.Forall₂.cons hhead ?_
      refine bodyFrontVarsOf_kinds_at p _ b (by simpa [Disc.term] using hsub) hv.1 ?_ hhead
      intro e he d Lw Y R a hx
      exact hc e (List.mem_cons_of_mem _ he) d Lw Y R a hx
  | p, fr, .local q (some l) b, hsub, hv, hc, hfr => by
      have hhead : FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ p) ((Body.front K b).map lo)
          (fr.take (bFrontLen List.length b)) := by
        rw [bFrontLen_length K, ← List.length_map (f := lo), frontKinds_take]; exact hfr
      refine List.Forall₂.cons hhead ?_
      rw [List.forall₂_map_right_iff]
      refine bodyFrontVarsOf_kinds_at (p ++ [Step.compR]) _ b ?_ hv.1 ?_ ?_
      · rw [sub_path hsub]; simp [Disc.term, Term.sub]
      · intro e he d Lw Y R a hx
        have := hc (e.1, Step.compR :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d Lw Y R a hx
        simpa [List.append_assoc] using this
      · rw [plusRho_append_of_ne K TL.σ lo t r₀ p (by decide)]; exact hhead
  | p, fr, .wrap q X chi d, hsub, hv, hc, hfr => by
      have hfl : dFrontLen List.length (.wrap q X chi d) = (Disc.front K (.wrap q X chi d)).length :=
        dFrontLen_length K _
      have hhead : FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ p) ((Disc.front K (.wrap q X chi d)).map lo)
          (fr.take (dFrontLen List.length (.wrap q X chi d))) := by
        rw [hfl, ← List.length_map (f := lo), frontKinds_take]; exact hfr
      refine List.Forall₂.cons hhead ?_
      rw [List.forall₂_map_right_iff]
      have hps : p ++ wrapSteps = ((p ++ [Step.compR]) ++ [Step.compR] ++ [Step.tens_r]) ++ [Step.tens_l] := by
        simp [wrapSteps]
      have hsub' : t.sub ((p ++ [Step.compR]) ++ [Step.compR] ++ [Step.tens_r] ++ [Step.tens_r]) =
          some (.ident (dualStr K X)) := by
        rw [show (p ++ [Step.compR]) ++ [Step.compR] ++ [Step.tens_r] ++ [Step.tens_r] =
          p ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_r] by simp, sub_path hsub]; simp [Disc.term, Term.sub]
      have hrho : plusRho K TL.σ lo t r₀ (p ++ wrapSteps) =
          leftLift TL.σ ((dualStr K X).map lo) (plusRho K TL.σ lo t r₀ p) := by
        rw [hps, plusRho_append_tens_l K TL.σ lo t r₀ _ hsub', plusRho_append_of_ne K TL.σ lo t r₀ _ (by decide),
          plusRho_append_of_ne K TL.σ lo t r₀ _ (by decide), plusRho_append_of_ne K TL.σ lo t r₀ _ (by decide)]
        rfl
      refine frontVarsOf_kinds_at (p ++ wrapSteps) _ d ?_ hv.1 ?_ ?_
      · rw [sub_path hsub]; simp [Disc.term, Term.sub, wrapSteps]
      · intro e he d' Lw Y R a hx
        have := hc (e.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.2)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d' Lw Y R a hx
        simpa [wrapSteps, List.append_assoc] using this
      · rw [hrho]
        simp only [Disc.front, List.map_append] at hhead
        have h1 := (frontKinds_append _ _ _).mp hhead
        have h2 := (frontKinds_append _ _ _).mp h1.2
        simpa using h2.1
  | p, fr, .bend X, hsub, hv, hc, hfr => by
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      rw [dFrontLen_length K, ← List.length_map (f := lo), frontKinds_take]; exact hfr
  | p, fr, .pairing d Lw Y R a, hsub, hv, hc, hfr => by
      have hhead : FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ p) ((Disc.front K (.pairing d Lw Y R a)).map lo)
          (fr.take (dFrontLen List.length (.pairing d Lw Y R a))) := by
        rw [dFrontLen_length K, ← List.length_map (f := lo), frontKinds_take]; exact hfr
      refine List.Forall₂.cons hhead ?_
      obtain ⟨hlen, hck, hperm⟩ := hc (.pairing d Lw Y R a, []) (by simp [Disc.family]) d Lw Y R a rfl
      simp only [List.append_nil] at hlen hck
      set F := fr.take (dFrontLen List.length (.pairing d Lw Y R a)) with hF
      simp only [Disc.front, List.map_append] at hhead
      have hFl := FrontKinds.length_le hhead
      have hsplit := (frontKinds_append _ _ _).mp hhead
      rw [List.length_map] at hsplit
      have hLF : Lw.length ≤ F.length := by simp at hFl; omega
      have hchild : FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ (p ++ [Step.compL])) ((d.front K).map lo)
          (pairFront Lw.length F (capV p (.pairing d Lw Y R a))) := by
        rw [plusRho_append_of_ne K TL.σ lo t r₀ p (by decide), hv.2.1]
        have hw : (Lw ++ Y ++ dualStr K Y ++ R).map lo = Lw.map lo ++ ((Y ++ dualStr K Y).map lo ++ R.map lo) := by
          simp [List.append_assoc]
        rw [hw, frontKinds_append]
        constructor
        · rw [leftLift_append, hperm, ← frontKinds_take, List.length_map]
          unfold pairFront
          rw [List.take_left' (by simp; omega)]
          have := (frontKinds_take (Lw.map lo) F).mpr hsplit.1
          simpa using this
        · unfold pairFront
          rw [List.length_map, List.drop_left' (by simp; omega), frontKinds_append]
          constructor
          · rw [← frontKinds_take, List.length_map, ← hlen, List.take_left]
            exact hck
          · rw [List.length_map, ← hlen, List.drop_left]; exact hsplit.2
      have ih := frontVarsOf_kinds_at (p ++ [Step.compL]) (pairFront Lw.length F (capV p (.pairing d Lw Y R a))) d
        (by rw [sub_path hsub]; simp [Disc.term, Term.sub]) hv.1
        (by
          intro e he d' Lw' Y' R' a' hx
          have := hc (e.1, Step.compL :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
            d' Lw' Y' R' a' hx
          simpa [List.append_assoc] using this) hchild
      split_ifs
      · rw [List.forall₂_map_right_iff]; exact forall₂_tail ih
      · rw [List.forall₂_map_right_iff]; exact ih
  | p, fr, .bendFront q d X, hsub, hv, hc, hfr => by
      have hhead : FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ p) ((Disc.front K (.bendFront q d X)).map lo)
          (fr.take (dFrontLen List.length (.bendFront q d X))) := by
        rw [dFrontLen_length K, ← List.length_map (f := lo), frontKinds_take]; exact hfr
      refine List.Forall₂.cons hhead ?_
      rw [List.forall₂_map_right_iff]
      have hps : p ++ bendFrontSteps = (p ++ [Step.compR]) ++ [Step.tens_l] := by simp [bendFrontSteps]
      have hsub' : t.sub ((p ++ [Step.compR]) ++ [Step.tens_r]) = some (.ident (dualStr K X)) := by
        rw [List.append_assoc, sub_path hsub]; simp [Disc.term, Term.sub]
      have hrho : plusRho K TL.σ lo t r₀ (p ++ bendFrontSteps) =
          leftLift TL.σ ((dualStr K X).map lo) (plusRho K TL.σ lo t r₀ p) := by
        rw [hps, plusRho_append_tens_l K TL.σ lo t r₀ _ hsub', plusRho_append_of_ne K TL.σ lo t r₀ _ (by decide)]
        rfl
      refine frontVarsOf_kinds_at (p ++ bendFrontSteps) _ d ?_ hv.1 ?_ ?_
      · rw [sub_path hsub]; simp [Disc.term, Term.sub, bendFrontSteps]
      · intro e he d' Lw Y R a hx
        have := hc (e.1, Step.compR :: Step.tens_l :: e.2)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)) d' Lw Y R a hx
        simpa [bendFrontSteps, List.append_assoc] using this
      · rw [hrho]
        simp only [Disc.front, List.map_append] at hhead
        exact ((frontKinds_append _ _ _).mp hhead).1

theorem bodyFrontVarsOf_kinds_at : ∀ (p : List Step) (fr : List ℕ) (b : Body W A), t.sub p = some (b.term K) →
    b.Valid K → BodyCapKinds TL E r₀ K lo t capV p b →
    FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ p) ((b.front K).map lo) fr →
    List.Forall₂ (fun e d => FrontKinds TL E r₀ (plusRho K TL.σ lo t r₀ e.1) ((d.1.front K).map lo) e.2)
      (bodyFrontVarsOf List.length leaf capV p fr b) (bodyPrunedFamily leaf b)
  | p, fr, .nil, _, _, _, _ => List.Forall₂.nil
  | p, fr, .disc d r, hsub, hv, hc, hfr => by
      simp only [Body.front, List.map_append] at hfr
      have hsplit := (frontKinds_append _ _ _).mp hfr
      have hsubr : t.sub (p ++ [Step.tens_r]) = some (r.term K) := by
        rw [sub_path hsub]; simp [Body.term, Term.sub]
      have htg := (Body.term_typed K r hv.2).2.2
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_right_iff]
        refine frontVarsOf_kinds_at (p ++ [Step.tens_l]) fr d (by rw [sub_path hsub]; simp [Body.term, Term.sub])
          hv.1 ?_ ?_
        · intro e he d' Lw Y R a hx
          have := hc (e.1, Step.tens_l :: e.2) (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
            d' Lw Y R a hx
          simpa [List.append_assoc] using this
        · rw [plusRho_append_tens_l K TL.σ lo t r₀ p hsubr, htg]; exact hsplit.1
      · rw [List.forall₂_map_right_iff]
        refine bodyFrontVarsOf_kinds_at (p ++ [Step.tens_r]) _ r hsubr hv.2 ?_ ?_
        · intro e he d' Lw Y R a hx
          have := hc (e.1, Step.tens_r :: e.2) (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
            d' Lw Y R a hx
          simpa [List.append_assoc] using this
        · rw [plusRho_append_of_ne K TL.σ lo t r₀ p (by decide), dFrontLen_length K, ← List.length_map (f := lo)]
          exact hsplit.2
  | p, fr, .leg w r, hsub, hv, hc, hfr => by
      simp only [Body.front, List.map_append] at hfr
      have hsplit := (frontKinds_append _ _ _).mp hfr
      simp only [bodyFrontVarsOf, bodyPrunedFamily]
      rw [List.forall₂_map_right_iff]
      refine bodyFrontVarsOf_kinds_at (p ++ [Step.tens_r]) _ r (by rw [sub_path hsub]; simp [Body.term, Term.sub])
        hv ?_ ?_
      · intro e he d' Lw Y R a hx
        have := hc (e.1, Step.tens_r :: e.2) (List.mem_map.mpr ⟨e, he, rfl⟩) d' Lw Y R a hx
        simpa [List.append_assoc] using this
      · rw [plusRho_append_of_ne K TL.σ lo t r₀ p (by decide), ← List.length_map (f := lo)]
        exact hsplit.2
end

/-- **The readers at the coordinates of the front of every disc of the pruned family of `Δ` are the letters of its
front at their lifts** (Lemma 13.17, in the proof of Lemma 14.36): for a valid disc `Δ` with empty front whose readers of
every pairing are the letters of `Y Y^∨` at their lifts, every entry of `frontVarsOf` at the position of a disc of the
pruned family lists coordinates whose readers, read at `r₀`, are the letters of the front of the disc at their lifts from
the right lift of its position. -/
theorem frontVarsOf_kinds (Δ : Disc W A) (hv : Δ.Valid K) (hfront : Δ.front K = [])
    (hc : CapKinds TL E r₀ K lo (Δ.term K) capV [] Δ) :
    List.Forall₂ (fun e d => FrontKinds TL E r₀ (plusRho K TL.σ lo (Δ.term K) r₀ e.1) ((d.1.front K).map lo) e.2)
      (frontVarsOf List.length leaf capV [] [] Δ) (discPrunedFamily leaf Δ) := by
  refine frontVarsOf_kinds_at leaf [] [] Δ (by cases Δ.term K <;> rfl) hv hc ?_
  rw [hfront]; trivial

end Family

end SymPlGH.Paper.Section14Record
