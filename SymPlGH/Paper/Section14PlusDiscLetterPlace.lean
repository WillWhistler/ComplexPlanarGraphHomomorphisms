module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodRead

/-!
# The parts of the disc of the root read by the letter entries (Section 14.10, Lemma 14.47)

Every root entry of `Record.letterEs'` names a part of the term of the disc with seams of the root, at the path of the
entry, of the kind of the entry (`Record.letterEs'_placed`): a local tensor of a fixed node is the expansion of the node,
a cup is the cup of a string of the length of the entry, an identity is an identity, a part read as a whole disc is the
term of a disc of the family. So the written-out term has the written-out part at the path (`compressedSub`), with its
first leaf read by `compressedBase`, and the part sits there with a first composite, a first variable and a right lift
(`PosAtL`).

* `LocD`, `LocB`: where a part of a disc or of a construction (C1) lies (`EntPlaced`); `BEntPlaced`, `PEntPlaced`: the
  entries of a construction (C1) and of a local tensor in its port;
* `okD`: the kind of an entry and the part of the disc;
* `splitOK_letter`: the splitting of the kinds by the placed cups (`splitAtL`, `cutAtL`) keeps `okD`;
* `Record.letterEs'_placed`: the induction over the nodes;
* `letterEs'_root_placed`: the placement in the written-out term of the root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Loc

variable {W A : Type} (K : Kinds W A) {π : Type} (isDisc : π → Bool)

/-- **Where a part of the term of a disc lies**, for an entry of the kind `p`: a part read as a whole disc is the term
of a disc of the family, any other part is a map of the kinds or an identity of the legs of `Λ` or in a local tensor in
its port; or the part is one that every cup keeps. -/
def LocD (d : Disc W A) (P : List Step) (u : Term W A) (p : π) : Prop :=
  (if isDisc p then ∃ d', u = d'.term K ∧ FamDiscAt d P d'
    else (∃ a, u = .atom a) ∨ ∃ w, u = .ident w ∧ IdAt d P w) ∨ KeptAt K d P u

/-- Where a part of the term of a construction (C1) lies. -/
def LocB (b : Body W A) (P : List Step) (u : Term W A) (p : π) : Prop :=
  (if isDisc p then ∃ d', u = d'.term K ∧ FamDiscAtB b P d'
    else (∃ a, u = .atom a) ∨ ∃ w, u = .ident w ∧ IdAtB b P w) ∨ KeptAtB K b P u

/-- **An entry of a construction (C1) reads its part.** -/
def BEntPlaced (ok : ℕ → π → Term W A → Prop) (b : Body W A) (e : List Step × List W × (List Step × ℕ × π)) : Prop :=
  ∃ u, (b.term K).sub (e.1 ++ e.2.2.1) = some u ∧ ok e.2.2.2.1 e.2.2.2.2 u ∧ LocB K isDisc b (e.1 ++ e.2.2.1) u e.2.2.2.2

/-- **An entry of a local tensor in its port reads its part**: at the position `[]`, the part at its path. -/
def PEntPlaced (ok : ℕ → π → Term W A → Prop) (t : Term W A) (e : List Step × List W × (List Step × ℕ × π)) : Prop :=
  e.1 = [] ∧ ∃ u, t.sub e.2.2.1 = some u ∧ ok e.2.2.2.1 e.2.2.2.2 u

variable {K isDisc}

theorem entPlaced_iff {ok : ℕ → π → Term W A → Prop} {d : Disc W A} {e : List Step × List W × (List Step × ℕ × π)} :
    EntPlaced K isDisc ok d e ↔
      ∃ u, (d.term K).sub (e.1 ++ e.2.2.1) = some u ∧ ok e.2.2.2.1 e.2.2.2.2 u ∧
        LocD K isDisc d (e.1 ++ e.2.2.1) u e.2.2.2.2 := Iff.rfl

theorem locB_disc {d : Disc W A} {r : Body W A} {P : List Step} {u : Term W A} {p : π}
    (h : LocD K isDisc d P u p) : LocB K isDisc (.disc d r) (Step.tens_l :: P) u p := by
  unfold LocD at h; unfold LocB
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .disc h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .disc h2⟩
  · exact Or.inr (.disc h)

theorem locB_discR {d : Disc W A} {r : Body W A} {P : List Step} {u : Term W A} {p : π}
    (h : LocB K isDisc r P u p) : LocB K isDisc (.disc d r) (Step.tens_r :: P) u p := by
  unfold LocB at h ⊢
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .discR h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .discR h2⟩
  · exact Or.inr (.discR h)

theorem locB_legR {w₀ : List W} {r : Body W A} {P : List Step} {u : Term W A} {p : π}
    (h : LocB K isDisc r P u p) : LocB K isDisc (.leg w₀ r) (Step.tens_r :: P) u p := by
  unfold LocB at h ⊢
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .legR h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .legR h2⟩
  · exact Or.inr (.legR h)

theorem locD_body {q : List W} {b : Body W A} {P : List Step} {u : Term W A} {p : π}
    (h : LocB K isDisc b P u p) : LocD K isDisc (.local q none b) P u p := by
  unfold LocB at h; unfold LocD
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .body h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .body h2⟩
  · exact Or.inr (.body h)

theorem locD_bodyL {q : List W} {l : Term W A} {b : Body W A} {P : List Step} {u : Term W A} {p : π}
    (h : LocB K isDisc b P u p) : LocD K isDisc (.local q (some l) b) (Step.compR :: P) u p := by
  unfold LocB at h; unfold LocD
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .bodyL h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .bodyL h2⟩
  · exact Or.inr (.bodyL h)

theorem locD_lam {q : List W} {l : Term W A} {b : Body W A} {P : List Step} {u : Term W A} {p : π}
    (h : l.sub P = some u) : LocD K isDisc (.local q (some l) b) (Step.compL :: P) u p :=
  Or.inr (.lam h)

theorem locD_self {d : Disc W A} {p : π} (hp : isDisc p = true) : LocD K isDisc d [] (d.term K) p := by
  unfold LocD; simp only [hp, ite_true]; exact Or.inl ⟨d, rfl, .self⟩

theorem locD_atom {d : Disc W A} {P : List Step} {a : A} {p : π} (hp : isDisc p = false) :
    LocD K isDisc d P (.atom a) p := by
  unfold LocD; simp only [hp, Bool.false_eq_true, ite_false]; exact Or.inl (Or.inl ⟨a, rfl⟩)

theorem locB_atom {b : Body W A} {P : List Step} {a : A} {p : π} (hp : isDisc p = false) :
    LocB K isDisc b P (.atom a) p := by
  unfold LocB; simp only [hp, Bool.false_eq_true, ite_false]; exact Or.inl (Or.inl ⟨a, rfl⟩)

theorem locB_leg {w : List W} {r : Body W A} {p : π} (hp : isDisc p = false) :
    LocB K isDisc (.leg w r) [Step.tens_l] (.ident w) p := by
  unfold LocB; simp only [hp, Bool.false_eq_true, ite_false]; exact Or.inl (Or.inr ⟨w, rfl, .leg⟩)

/-! ### Constructions (C1) one after the other -/

theorem append_sub_left : ∀ (ba bb : Body W A) (P : List Step) (a : A), (ba.term K).sub P = some (.atom a) →
    ((ba.append bb).term K).sub P = some (.atom a)
  | .nil, _, P, a, h => by simp only [Body.term] at h; exact absurd h (ident_sub_ne_atom [] a P)
  | .disc d r, bb, P, a, h => by
      rcases P with _ | ⟨s, P⟩
      · simp [Body.term, Term.sub] at h
      cases s
      · simp [Body.term, Term.sub] at h
      · simp [Body.term, Term.sub] at h
      · simpa [Body.append, Body.term, Term.sub] using h
      · simp only [Body.append, Body.term, Term.sub] at h ⊢; exact append_sub_left r bb P a h
  | .leg w r, bb, P, a, h => by
      rcases P with _ | ⟨s, P⟩
      · simp [Body.term, Term.sub] at h
      cases s
      · simp [Body.term, Term.sub] at h
      · simp [Body.term, Term.sub] at h
      · simpa [Body.append, Body.term, Term.sub] using h
      · simp only [Body.append, Body.term, Term.sub] at h ⊢; exact append_sub_left r bb P a h

theorem append_sub_right : ∀ (ba bb : Body W A) (P : List Step),
    ((ba.append bb).term K).sub (tensRs ba.items.length ++ P) = (bb.term K).sub P
  | .nil, _, _ => by simp [Body.append, Body.items, tensRs]
  | .disc d r, bb, P => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append, Body.term, Term.sub]
      exact append_sub_right r bb P
  | .leg w r, bb, P => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append, Body.term, Term.sub]
      exact append_sub_right r bb P

theorem famDiscAtB_append_left {bb : Body W A} :
    ∀ {ba : Body W A} {P : List Step} {d' : Disc W A}, FamDiscAtB ba P d' → FamDiscAtB (ba.append bb) P d'
  | _, _, _, .disc h => .disc h
  | _, _, _, .discR h => .discR (famDiscAtB_append_left h)
  | _, _, _, .legR h => .legR (famDiscAtB_append_left h)

theorem idAtB_append_left {bb : Body W A} :
    ∀ {ba : Body W A} {P : List Step} {w : List W}, IdAtB ba P w → IdAtB (ba.append bb) P w
  | _, _, _, .leg => .leg
  | _, _, _, .legR h => .legR (idAtB_append_left h)
  | _, _, _, .disc h => .disc h
  | _, _, _, .discR h => .discR (idAtB_append_left h)

theorem keptAtB_append_left {bb : Body W A} :
    ∀ {ba : Body W A} {P : List Step} {u : Term W A}, KeptAtB K ba P u → KeptAtB K (ba.append bb) P u
  | _, _, _, .disc h => .disc h
  | _, _, _, .discR h => .discR (keptAtB_append_left h)
  | _, _, _, .legR h => .legR (keptAtB_append_left h)

theorem locB_append_left {ba bb : Body W A} {P : List Step} {u : Term W A} {p : π}
    (h : LocB K isDisc ba P u p) : LocB K isDisc (ba.append bb) P u p := by
  unfold LocB at h ⊢
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, famDiscAtB_append_left h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, idAtB_append_left h2⟩
  · exact Or.inr (keptAtB_append_left h)

theorem locB_append_right : ∀ {ba bb : Body W A} {P : List Step} {u : Term W A} {p : π},
    LocB K isDisc bb P u p → LocB K isDisc (ba.append bb) (tensRs ba.items.length ++ P) u p
  | .nil, _, _, _, _, h => by simpa [Body.append, Body.items, tensRs] using h
  | .disc d r, _, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact locB_discR (locB_append_right h)
  | .leg w r, _, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact locB_legR (locB_append_right h)

/-! ### The entries under the constructions -/

variable {ok : ℕ → π → Term W A → Prop}

theorem bEntPlaced_disc {d : Disc W A} {r : Body W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : EntPlaced K isDisc ok d e) : BEntPlaced K isDisc ok (.disc d r) ([Step.tens_l] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Body.term, Term.sub] using hu
  · simpa using locB_disc hl

theorem entPlaced_juxtL {q : List W} {da db : Disc W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : EntPlaced K isDisc ok da e) :
    EntPlaced K isDisc ok (.local q none (.disc da (.disc db .nil))) ([Step.tens_l] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Disc.term, Body.term, Term.sub] using hu
  · simpa [LocD] using locD_body (locB_disc (r := .disc db .nil) hl)

theorem entPlaced_juxtR {q : List W} {da db : Disc W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : EntPlaced K isDisc ok db e) :
    EntPlaced K isDisc ok (.local q none (.disc da (.disc db .nil))) ([Step.tens_r, Step.tens_l] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Disc.term, Body.term, Term.sub] using hu
  · simpa [LocD] using locD_body (locB_discR (d := da) (locB_disc (r := .nil) hl))

theorem entPlaced_bodyL {q : List W} {l : Term W A} {b : Body W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : BEntPlaced K isDisc ok b e) : EntPlaced K isDisc ok (.local q (some l) b) ([Step.compR] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Disc.term, Term.sub] using hu
  · simpa [LocD] using locD_bodyL (q := q) (l := l) hl

theorem entPlaced_lamE {q : List W} {l : Term W A} {b : Body W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : PEntPlaced ok l e) :
    EntPlaced K isDisc ok (.local q (some l) b) (e.1, e.2.1, ([Step.compL] ++ e.2.2.1, e.2.2.2)) := by
  obtain ⟨h0, u, hu, hok⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [h0, Disc.term, Term.sub] using hu
  · simpa [h0, LocD] using locD_lam (K := K) (isDisc := isDisc) (q := q) (b := b) (p := e.2.2.2.2) hu

theorem entPlaced_bendChild {Z X : List W} {l : Term W A} {da : Disc W A}
    {e : List Step × List W × (List Step × ℕ × π)} (he : EntPlaced K isDisc ok da e) :
    EntPlaced K isDisc ok (.local Z (some l) (.leg X (.disc da .nil)))
      ([Step.compR, Step.tens_r, Step.tens_l] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Disc.term, Body.term, Term.sub] using hu
  · simpa [LocD] using locD_bodyL (q := Z) (l := l) (locB_legR (w₀ := X) (locB_disc (r := .nil) hl))

theorem pEntPlaced_tensL {t t' : Term W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : PEntPlaced ok t e) : PEntPlaced ok (.tensor t t') (e.1, e.2.1, ([Step.tens_l] ++ e.2.2.1, e.2.2.2)) := by
  obtain ⟨h0, u, hu, hok⟩ := he
  exact ⟨h0, u, by simpa [Term.sub] using hu, hok⟩

theorem pEntPlaced_tensR {t t' : Term W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : PEntPlaced ok t' e) : PEntPlaced ok (.tensor t t') (e.1, e.2.1, ([Step.tens_r] ++ e.2.2.1, e.2.2.2)) := by
  obtain ⟨h0, u, hu, hok⟩ := he
  exact ⟨h0, u, by simpa [Term.sub] using hu, hok⟩

theorem famDiscAtB_sub_append_left {bb : Body W A} {ba : Body W A} {P : List Step} {d' : Disc W A}
    (h : FamDiscAtB ba P d') : ((ba.append bb).term K).sub P = (ba.term K).sub P := by
  rw [FamDiscAtB.sub (famDiscAtB_append_left h), FamDiscAtB.sub h]

theorem bEntPlaced_appendL {ba bb : Body W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : BEntPlaced K isDisc ok ba e) : BEntPlaced K isDisc ok (ba.append bb) e := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, locB_append_left hl⟩
  unfold LocB at hl
  rcases hl with hl | hl
  · split_ifs at hl
    · obtain ⟨d', rfl, h⟩ := hl; exact FamDiscAtB.sub (famDiscAtB_append_left h)
    · rcases hl with ⟨a, rfl⟩ | ⟨w, rfl, h⟩
      · exact append_sub_left ba bb _ a hu
      · exact IdAtB.sub (idAtB_append_left h)
  · exact KeptAtB.sub (keptAtB_append_left hl)

theorem bEntPlaced_appendR {ba bb : Body W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : BEntPlaced K isDisc ok bb e) :
    BEntPlaced K isDisc ok (ba.append bb) (tensRs ba.items.length ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [List.append_assoc, append_sub_right] using hu
  · simpa [List.append_assoc] using locB_append_right (ba := ba) hl

end Loc

/-- **The nodes whose entries `ext` gives**: the maps of rotated forms, the rotations, the closings and the detached
trees. -/
def IsExtNode : ENode → Prop
  | .rotate _ _ => True
  | .close _ _ _ => True
  | .detached _ _ => True
  | .rotMap _ _ _ _ => True
  | _ => False

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

local notation "𝐊" => plusKinds Cat r.program
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The kind of an entry and the part of the disc it reads**, for an entry at the leaf `oT` of `D⁺`: a local tensor is
the expansion of a node standing at `oT`, with the number of leaves of the entry; a cup is the cup of a string of the
length of the entry; the cups of the ports of a bend are a cup; identities are an identity; a part read as a whole disc
is any part; a part read at its source and a part of the given kinds (`extOK`) are no identity. -/
def okD (extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop) (oT : ℕ) :
    LetterPart → Term Letter (Piece P) → Prop
  | .loc n, u => ∃ a i, u = .atom a ∧ WrapNodeAt Cat K r i oT ∧ a.expr = Record.xAt Cat K r i ∧ n = leafCount a.expr
  | .cup len _, u => ∃ X, u = .atom ((𝐊).cup X) ∧ X.length = len
  | .cups _, u => ∃ X, u = .atom ((𝐊).cup X)
  | .idents _ _ _, u => ∃ w, u = .ident w
  | .front _ _ _ _, _ => True
  | .back _ _, u => ∀ w, u ≠ .ident w
  | .ext tag args, u => extOK oT tag args u ∧ ∀ w, u ≠ .ident w

variable {Cat K r} in
/-- **The splitting of the kinds by the placed cups keeps the parts they read** (`splitAtL`, `cutAtL`). -/
theorem splitOK_letter (extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop) :
    SplitOK (𝐊) isDiscL (okD Cat K r extOK) splitAtL cutAtL where
  ident oT p w k hp hok _ := by
    cases p with
    | loc n => obtain ⟨a, i, h, -⟩ := hok; cases h
    | cup len st => obtain ⟨X, h, -⟩ := hok; cases h
    | cups ls => obtain ⟨X, h⟩ := hok; cases h
    | idents ls lo hi => exact ⟨_, _, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    | front ls off lo hi => simp [isDiscL] at hp
    | back ls st => exact absurd rfl (hok w)
    | ext tag args => exact absurd rfl (hok.2 w)
  disc oT p d' k X hp _ := by
    cases p with
    | front ls off lo hi => exact ⟨_, _, rfl, rfl, rfl, trivial, trivial⟩
    | _ => simp [isDiscL] at hp

/-- **The local tensor of a fixed node is its expansion**, where the legs of the expansion are those of the disc at the
node. -/
theorem Record.xAt_of_occSel {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e)
    (hleg : ∀ j o a, rleg i j o a = leg i j o a) {t : ℕ} {sr tg : List ℕ} {x : CExpr P.R.signature}
    (hfx : e = .fixed t sr tg ∨ e = .fixedMap t sr tg)
    (hx : Cat.occSelAt r.program leg i 0 (Cat.fixed t (legWord r.program sr) (legWord r.program tg))
      (Cat.flatW (legWord r.program sr)) (Cat.flatW (legWord r.program tg)) = some x) :
    Record.xAt Cat K r i = x := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hl : rleg i = leg i := funext fun j => funext fun o => funext fun a => hleg j o a
  have hsel : Cat.occSelAt r.program (rleg) i 0 (Cat.fixed t (legWord r.program sr) (legWord r.program tg))
      (Cat.flatW (legWord r.program sr)) (Cat.flatW (legWord r.program tg)) = some x := by
    simpa [PlusCatalogue.occSelAt, PlusCatalogue.occAt, hl] using hx
  unfold Record.xAt
  rw [plusAt_eq _ _ _ _ _ hi, he']
  rcases hfx with rfl | rfl <;> simp [PlusCatalogue.nodePlus, hsel]

variable (ext : ExtLetterEs) (extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop)

/-- **The entries of the node `i` standing at the leaf `o` read their parts**: those of its disc, of its construction
(C1) and of its local tensor in its port. -/
def Record.LetterPlacedAt (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (Record.letterEs' Cat K r leg cands ext i o).1, EntPlaced (𝐊) isDiscL (okD Cat K r extOK) Δ e) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (Record.letterEs' Cat K r leg cands ext i o).2.1, BEntPlaced (𝐊) isDiscL (okD Cat K r extOK) b e) ∧
    (∀ t, (Record.partsAt' Cat leg cands K r i).port = some t →
      ∀ e ∈ (Record.letterEs' Cat K r leg cands ext i o).2.2, PEntPlaced (okD Cat K r extOK) t e)

/-- The entries of the children of the node `i` standing at the leaf `o`, as `Record.letterEs'` passes them to `ext`. -/
def Record.letterSub (i o : ℕ) : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry :=
  fun a p => if a < i then Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i p o) else ([], [], [])

variable {Cat r} in
/-- **The entries of a composite of two nodes** (`compParts`): those of the local tensor in its port of the first, inside
its local tensor, and those of the construction (C1) of the second. -/
theorem compParts_placed {ok : ℕ → LetterPart → Term Letter (Piece P) → Prop} {na nm : NodeParts P}
    {Ea Em : List LetterEntry}
    (hA : ∀ t, na.port = some t → ∀ e ∈ Ea, PEntPlaced ok t e)
    (hM : ∀ b, nm.body = some b → ∀ e ∈ Em, BEntPlaced (𝐊) isDiscL ok b e) :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ →
      ∀ e ∈ innerL [Step.compL] Ea ++ prefL [Step.compR] Em, EntPlaced (𝐊) isDiscL ok Δ e) ∧
    (∀ b, (compParts Cat r.program na nm).body = some b →
      ∀ e ∈ prefL [Step.tens_l] (innerL [Step.compL] Ea ++ prefL [Step.compR] Em), BEntPlaced (𝐊) isDiscL ok b e) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | b <;> simp only []
  · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
  · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
  · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
  split_ifs
  · have hD : ∀ e ∈ innerL [Step.compL] Ea ++ prefL [Step.compR] Em,
        EntPlaced (𝐊) isDiscL ok (.local (l.src (𝐊)) (some l) b) e := by
      intro e he
      simp only [innerL, prefL, List.mem_append, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
      · exact entPlaced_lamE (hA l hl e0 he0)
      · exact entPlaced_bodyL (hM b hb e0 he0)
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
    · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
    · simp only [discParts, Option.some.injEq] at hbd; subst hbd
      intro e he
      simp only [prefL, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      exact bEntPlaced_disc (hD e0 he0)
  · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩

variable {Cat r} in
/-- The entries of a disc of a node, and of its construction (C1) with the one disc. -/
theorem disc_placed {ok : ℕ → LetterPart → Term Letter (Piece P) → Prop} {Δ : Disc Letter (Piece P)}
    {E : List LetterEntry} (h : ∀ e ∈ E, EntPlaced (𝐊) isDiscL ok Δ e) :
    ∀ e ∈ prefL [Step.tens_l] E, BEntPlaced (𝐊) isDiscL ok (.disc Δ .nil) e := by
  intro e he
  simp only [prefL, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  exact bEntPlaced_disc (h e0 he0)

/-- **The letter entries of every node standing in `D⁺` read their parts** in the family with seams: an induction over
the nodes, where the legs of the expansion at the nodes other than the maps of rotated forms are those of the discs
(`hleg`) and the entries that `ext` gives read their parts (`hext`). -/
theorem Record.letterEs'_placed
    (hleg : ∀ i e, r.exprs[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ i o E, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → IsExtNode E →
      (∀ a p, a < i → WrapNodeAt Cat K r a (Record.childOff Cat K r i p o) →
        Record.LetterPlacedAt Cat K r leg cands ext extOK a (Record.childOff Cat K r i p o)) →
      (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
        ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).1, EntPlaced (𝐊) isDiscL (okD Cat K r extOK) Δ e) ∧
      (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
        ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).2,
          BEntPlaced (𝐊) isDiscL (okD Cat K r extOK) b e)) :
    ∀ i o, WrapNodeAt Cat K r i o → Record.LetterPlacedAt Cat K r leg cands ext extOK i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  by_cases hi : i < r.exprs.length
  swap
  · refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)] at h <;>
      cases h
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hch : ∀ (E : ENode) (a : ℕ) (p : List Step), r.exprs[i] = E → WrapChild E a p →
      a < i ∧ Record.envParts' Cat leg cands K r i a = Record.partsAt' Cat leg cands K r a ∧
        Record.LetterPlacedAt Cat K r leg cands ext extOK a (Record.childOff Cat K r i p o) := by
    intro E a p hE h
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw (hsome E hE) h
    exact ⟨hai, by simp [Record.envParts', hai], ih a hai _ hwa⟩
  have hX := fun E (hE : r.exprs[i] = E) (hx : IsExtNode E) =>
    hext i o E hw (hsome E hE) hx (fun a p hai hwa => ih a hai _ hwa)
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  unfold Record.LetterPlacedAt
  generalize hL : Record.letterEs' Cat K r leg cands ext i o = L
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)] at hL
  cases heq : r.exprs[i] with
  | fixed t s g =>
    simp only [heq] at hL
    subst hL
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts]
    split
    next x hx =>
      have hxa := Record.xAt_of_occSel Cat K r leg (hsome _ heq)
        (hleg i _ (hsome _ heq) (by intro _ _ _ _ h; cases h)) (Or.inl rfl) hx
      have hok : okD Cat K r extOK o (.loc (leafCount (Record.xAt Cat K r i)))
          (.atom (localPiece x (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)))) :=
        ⟨_, i, rfl, hw, by rw [hxa]; rfl, by rw [hxa]; rfl⟩
      refine ⟨fun Δ hΔ e he => ?_, fun b hb e he => ?_, fun u hu e he => ?_⟩
      · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
        simp only [partL, List.mem_singleton] at he; subst he
        exact ⟨_, by simp [Disc.term, Term.sub], hok, locD_atom rfl⟩
      · simp only [localParts, Option.some.injEq] at hb; subst hb
        simp only [partL, List.mem_singleton] at he; subst he
        exact ⟨_, by simp [Body.term, Disc.term, Term.sub], hok, locB_atom rfl⟩
      · simp only [localParts, Option.some.injEq] at hu; subst hu
        simp only [partL, List.mem_singleton] at he; subst he
        exact ⟨rfl, _, by simp [Term.sub], hok⟩
    next => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
  | fixedMap t s g =>
    simp only [heq] at hL
    subst hL
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts]
    split
    next x hx =>
      have hxa := Record.xAt_of_occSel Cat K r leg (hsome _ heq)
        (hleg i _ (hsome _ heq) (by intro _ _ _ _ h; cases h)) (Or.inr rfl) hx
      have hok : okD Cat K r extOK o (.loc (leafCount (Record.xAt Cat K r i)))
          (.atom (localPiece x (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)))) :=
        ⟨_, i, rfl, hw, by rw [hxa]; rfl, by rw [hxa]; rfl⟩
      refine ⟨fun Δ hΔ e he => ?_, fun b hb e he => ?_, fun u hu e he => ?_⟩
      · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
        simp only [partL, List.mem_singleton] at he; subst he
        exact ⟨_, by simp [Disc.term, Term.sub], hok, locD_atom rfl⟩
      · simp only [localParts, Option.some.injEq] at hb; subst hb
        simp only [partL, List.mem_singleton] at he; subst he
        exact ⟨_, by simp [Body.term, Disc.term, Term.sub], hok, locB_atom rfl⟩
      · simp only [localParts, Option.some.injEq] at hu; subst hu
        simp only [partL, List.mem_singleton] at he; subst he
        exact ⟨rfl, _, by simp [Term.sub], hok⟩
    next => exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
  | cup p =>
    simp only [heq] at hL
    subst hL
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts]
    have hok : okD Cat K r extOK o (.cup (Cat.flatW (r.program.word p)).length 0)
        (.atom ((𝐊).cup (Cat.flatW (r.program.word p)))) 
      := ⟨_, ⟨rfl, rfl⟩⟩
    refine ⟨fun Δ hΔ e he => ?_, fun b hb e he => ?_, fun u hu e he => ?_⟩
    · simp only [Option.some.injEq] at hΔ; subst hΔ
      simp only [partL, List.mem_singleton] at he; subst he
      exact ⟨_, by simp [Disc.term, Term.sub], hok, locD_atom rfl⟩
    · simp only [Option.some.injEq] at hb; subst hb
      simp only [partL, List.mem_singleton] at he; subst he
      exact ⟨_, by simp [Body.term, Disc.term, Term.sub], hok, locB_atom rfl⟩
    · simp only [Option.some.injEq] at hu; subst hu
      simp only [partL, List.mem_singleton] at he; subst he
      exact ⟨rfl, _, by simp [Term.sub], hok⟩
  | ident p =>
    simp only [heq] at hL
    subst hL
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts]
    refine ⟨fun Δ hΔ e he => (by simp at hΔ), fun b hb e he => ?_, fun u hu e he => ?_⟩
    · simp only [Option.some.injEq] at hb; subst hb
      simp only [partL, List.mem_singleton] at he; subst he
      exact ⟨.ident (Cat.flatW (r.program.word p)), by simp [Body.term, Term.sub], ⟨_, rfl⟩, locB_leg rfl⟩
    · simp only [Option.some.injEq] at hu; subst hu
      simp only [partL, List.mem_singleton] at he; subst he
      exact ⟨rfl, .ident (Cat.flatW (r.program.word p)), by simp [Term.sub], ⟨_, rfl⟩⟩
  | juxt a b =>
    simp only [heq] at hL
    subst hL
    obtain ⟨ha, hea, Pa⟩ := hch _ a [Step.tens_l] heq .juxtL
    obtain ⟨hb, heb, Pb⟩ := hch _ b [Step.tens_r] heq .juxtR
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, heb, ha, hb, dite_true]
    refine ⟨fun Δ hΔ e he => ?_, fun bd hbd e he => ?_, fun _ h => (by simp at h)⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
      simp only [prefL, List.mem_append, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
      · exact entPlaced_juxtL (Pa.1 da hda e0 he0)
      · exact entPlaced_juxtR (Pb.1 db hdb e0 he0)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
      obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
      simp only [hba, Option.map_some, Option.getD_some, prefL, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e0, he0, rfl⟩
      · exact bEntPlaced_appendL (Pa.2.1 ba hba e he)
      · exact bEntPlaced_appendR (Pb.2.1 bb hbb e0 he0)
  | mtensor a b =>
    simp only [heq] at hL
    subst hL
    obtain ⟨ha, hea, Pa⟩ := hch _ a [Step.tens_l] heq .mtensorL
    obtain ⟨hb, heb, Pb⟩ := hch _ b [Step.tens_r] heq .mtensorR
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, heb, ha, hb, dite_true]
    refine ⟨fun Δ hΔ e he => ?_, fun bd hbd e he => ?_, fun t ht e he => ?_⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
      simp only [prefL, List.mem_append, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
      · exact entPlaced_juxtL (Pa.1 da hda e0 he0)
      · exact entPlaced_juxtR (Pb.1 db hdb e0 he0)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
      obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
      simp only [hba, Option.map_some, Option.getD_some, prefL, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e0, he0, rfl⟩
      · exact bEntPlaced_appendL (Pa.2.1 ba hba e he)
      · exact bEntPlaced_appendR (Pb.2.1 bb hbb e0 he0)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
      obtain ⟨pa, hpa, pb, hpb, rfl⟩ := ht
      simp only [innerL, List.mem_append, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
      · exact pEntPlaced_tensL (Pa.2.2 pa hpa e0 he0)
      · exact pEntPlaced_tensR (Pb.2.2 pb hpb e0 he0)
  | rotate a k =>
    simp only [heq] at hL; subst hL
    obtain ⟨h1, h2⟩ := hX _ heq trivial
    exact ⟨h1, h2, fun _ _ e he => by simp at he⟩
  | close a k p =>
    simp only [heq] at hL; subst hL
    obtain ⟨h1, h2⟩ := hX _ heq trivial
    exact ⟨h1, h2, fun _ _ e he => by simp at he⟩
  | detached t w =>
    simp only [heq] at hL; subst hL
    obtain ⟨h1, h2⟩ := hX _ heq trivial
    exact ⟨h1, h2, fun _ _ e he => by simp at he⟩
  | rotMap tR tL j k =>
    simp only [heq] at hL; subst hL
    obtain ⟨h1, h2⟩ := hX _ heq trivial
    exact ⟨h1, h2, fun _ _ e he => by simp at he⟩
  | transport p w inv =>
    simp only [heq] at hL; subst hL
    exact ⟨fun _ _ e he => by simp at he, fun _ _ e he => by simp at he, fun _ _ e he => by simp at he⟩
  | scalar c a =>
    simp only [heq] at hL; subst hL
    obtain ⟨ha, hea, Pa⟩ := hch _ a [] heq .scalar
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, ha, dite_true]
    exact Pa
  | apply m a =>
    simp only [heq] at hL; subst hL
    obtain ⟨ha, hea, Pa⟩ := hch _ a [Step.compL] heq .applyL
    obtain ⟨hm, hem, Pm⟩ := hch _ m [Step.compR] heq .applyR
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, hem, ha, hm, dite_true]
    obtain ⟨c1, c2⟩ := compParts_placed (Cat := Cat) (r := r) Pa.2.2 Pm.2.1
    exact ⟨c1, c2, fun _ _ e he => by simp at he⟩
  | mcomp a b =>
    simp only [heq] at hL; subst hL
    obtain ⟨ha, hea, Pa⟩ := hch _ a [Step.compL] heq .mcompL
    obtain ⟨hb, heb, Pb⟩ := hch _ b [Step.compR] heq .mcompR
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, regroupParts, hea, heb, ha, hb, dite_true]
    obtain ⟨c1, c2⟩ := compParts_placed (Cat := Cat) (r := r) Pa.2.2 Pb.2.1
    rcases hA : (Record.partsAt' Cat leg cands K r a).disc with _ | Δa <;>
      rcases hB : (Record.partsAt' Cat leg cands K r b).port with _ | tb <;>
      rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only []
    all_goals try exact ⟨c1, c2, fun _ _ e he => by simp at he⟩
    by_cases hc : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
    · simp only [hc, and_self, ite_true]
      have hD : ∀ e ∈ partL [] (Record.childOff Cat K r i [Step.compR] o)
          (.front ((leavesFrom (Record.xAt Cat K r b) 0).filterMap fun e => match e.2 with
            | .identity q => some (portWordAt (Cat.plusProgram r.program) q).length
            | _ => none) 0 0 none) :: (Record.letterEs' Cat K r leg cands ext a
              (Record.childOff Cat K r i [Step.compL] o)).1,
          EntPlaced (𝐊) isDiscL (okD Cat K r extOK) Δa e := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨Δa.term (𝐊), by simp [partL, Term.sub], trivial, locD_self rfl⟩
        · exact Pa.1 Δa hA e he
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_, fun _ _ e he => by simp at he⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact disc_placed hD
    · simp only [hc, ite_false]
      exact ⟨c1, c2, fun _ _ e he => by simp at he⟩
  | placeCup p a n =>
    simp only [heq] at hL; subst hL
    obtain ⟨ha, hea, Pa⟩ := hch _ a [Step.compL] heq .placeCup
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, ha, dite_true]
    rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c
    · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
    have hD : ∀ da, (Record.partsAt' Cat leg cands K r a).disc = some da →
        ∀ e ∈ partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
            (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 0 none) ::
          partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
            (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2))
              ((discLetters Cat r.program c.1).length + 2 * (Cat.flatW (r.program.word p)).length) 0 none) ::
          insCupsEL (𝐊) isDiscL splitAtL cutAtL da (discLetters Cat r.program c.1).length
            (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
            (fun j => ([], Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
              .cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
                (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum))
            (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1,
        EntPlaced (𝐊) isDiscL (okD Cat K r extOK)
          (da.insertCups (𝐊) (discLetters Cat r.program c.1).length (cupBlocks Cat r.program p (Record.gapPlan Cat K r)))
          e := by
      intro da hA e he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨_, ?_, trivial, locD_self rfl⟩; simp [partL, Term.sub]
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨_, ?_, trivial, locD_self rfl⟩; simp [partL, Term.sub]
      refine insCupsEL_placed (splitOK_letter extOK) da _ _ _ _ (fun j hj => ⟨rfl, rfl, ?_⟩) (Pa.1 da hA) e he
      exact ⟨_, rfl, by simp [List.getElem?_eq_getElem hj]⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hA : (Record.partsAt' Cat leg cands K r a).disc with _ | da
      · intro Δ hΔ; simp at hΔ
      · intro Δ hΔ; simp only [Option.map_some, Option.some.injEq] at hΔ; subst hΔ
        exact hD da hA
    · rcases hA : (Record.partsAt' Cat leg cands K r a).disc with _ | da
      · intro b hb; simp at hb
      · intro b hb; simp only [Option.map_some, Option.some.injEq] at hb; subst hb
        exact disc_placed (hD da hA)
    · rcases hT : (Record.partsAt' Cat leg cands K r a).port with _ | t
      · intro u hu; simp at hu
      cases t with
      | ident w =>
          intro u hu e he
          simp only [Option.bind_some, portCup, Option.some.injEq] at hu; subst hu
          simp only [partL, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · exact ⟨rfl, _, rfl, ⟨_, rfl⟩⟩
          · exact ⟨rfl, _, rfl, ⟨_, rfl⟩⟩
          · exact ⟨rfl, _, rfl, ⟨_, rfl⟩⟩
          · exact ⟨rfl, _, rfl, ⟨_, ⟨rfl, rfl⟩⟩⟩
          · exact ⟨rfl, _, rfl, ⟨_, rfl⟩⟩
      | _ => intro u hu; simp [portCup] at hu
  | bend a k =>
    simp only [heq] at hL; subst hL
    obtain ⟨ha, hea, Pa⟩ := hch _ a [Step.compR, Step.tens_r] heq .bend
    rw [hpe, heq, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
    simp only [nodeParts, hea, ha, dite_true]
    rcases hA : (Record.partsAt' Cat leg cands K r a).disc with _ | da
    · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
    rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.1) with _ | c
    · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
    simp only [discParts]
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_, fun _ h => (by simp at h)⟩
    · simp only [Option.some.injEq] at hΔ; subst hΔ
      split
      · intro e he
        simp only [partL, prefL, List.mem_cons, List.mem_map] at he
        rcases he with rfl | rfl | rfl | ⟨e0, he0, rfl⟩
        · exact ⟨_, rfl, ⟨_, rfl⟩, locD_lam rfl⟩
        · exact ⟨_, rfl, ⟨_, rfl⟩, locD_lam rfl⟩
        · exact ⟨_, rfl, ⟨_, rfl⟩, locD_bodyL (locB_leg rfl)⟩
        · exact entPlaced_bendChild (Pa.1 da hA e0 he0)
      · intro e he
        simp only [prefL, List.mem_map] at he
        obtain ⟨e0, he0, rfl⟩ := he
        exact entPlaced_bendChild (Pa.1 da hA e0 he0)
    · simp only [Option.some.injEq] at hbd; subst hbd
      split
      · refine disc_placed fun e he => ?_
        simp only [partL, prefL, List.mem_cons, List.mem_map] at he
        rcases he with rfl | rfl | rfl | ⟨e0, he0, rfl⟩
        · exact ⟨_, rfl, ⟨_, rfl⟩, locD_lam rfl⟩
        · exact ⟨_, rfl, ⟨_, rfl⟩, locD_lam rfl⟩
        · exact ⟨_, rfl, ⟨_, rfl⟩, locD_bodyL (locB_leg rfl)⟩
        · exact entPlaced_bendChild (Pa.1 da hA e0 he0)
      · refine disc_placed fun e he => ?_
        simp only [prefL, List.mem_map] at he
        obtain ⟨e0, he0, rfl⟩ := he
        exact entPlaced_bendChild (Pa.1 da hA e0 he0)

end Record


end SymPlGH.Paper.Section14Composite

/-! ## A part at a path of a written-out term sits there -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

theorem posAt_of_compressedSub_gen {n : ℕ} {S : CouponSignature n} {c : CExpr S} :
    ∀ (p : List Step) (c' e : CExpr S) (o i vb : ℕ), PosAt c c' o i vb → compressedSub c' p = some e →
      ∃ i' vb', PosAt c e (compressedBase c' p o) i' vb'
  | [], c', e, o, i, vb, h, hp => by
      simp only [compressedSub, Option.some.injEq] at hp; subst hp; exact ⟨i, vb, by simpa [compressedBase] using h⟩
  | s :: p, c', e, o, i, vb, h, hp => by
      cases s <;> cases c' <;> simp only [compressedSub, reduceCtorEq] at hp
      · exact posAt_of_compressedSub_gen p _ e _ _ _ h.compL hp
      · exact posAt_of_compressedSub_gen p _ e _ _ _ h.compR hp
      · exact posAt_of_compressedSub_gen p _ e _ _ _ h.tens_l hp
      · exact posAt_of_compressedSub_gen p _ e _ _ _ h.tens_r hp

/-- **A part at a path of an expression sits at the leaf `compressedBase`**, with a first composite and a first
variable. -/
theorem posAt_of_compressedSub {n : ℕ} {S : CouponSignature n} {c e : CExpr S} {p : List Step}
    (hp : compressedSub c p = some e) : ∃ i vb, PosAt c e (compressedBase c p 0) i vb :=
  posAt_of_compressedSub_gen p c e 0 0 0 .refl hp

/-- **A part at a path of an expression sits at the leaf `compressedBase`** with a first composite, a first variable
and the right lift it is read at. -/
theorem posAtL_of_compressedSub {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
    (outP : CExpr R₀.signature → H) (ρ : H) {c e : CExpr R₀.signature} {p : List Step}
    (hp : compressedSub c p = some e) : ∃ i vb l, PosAtL outP ρ c e (compressedBase c p 0) i vb l := by
  obtain ⟨i, vb, h⟩ := posAt_of_compressedSub hp
  obtain ⟨l, hl⟩ := h.exists_posAtL (outP := outP) ρ
  exact ⟨i, vb, l, hl⟩

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop)

local notation "𝐊" => plusKinds Cat r.program
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The root entries of the letter map read their parts in the written-out term of the disc of the root**: at every
root entry, the written-out term `cD` of the disc `Δ` of the root has at the path of the entry the written-out part `u`
of the kind of the entry (`okD`), lying as `LocD` says in the disc, and the part sits at the leaf `compressedBase` of
the path with a first composite, a first variable and the right lift it is read at. -/
theorem Record.letterEs'_root_placed
    (hleg : ∀ i e, r.exprs[i]? = some e → (∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ i o E, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → IsExtNode E →
      (∀ a p, a < i → WrapNodeAt Cat K r a (Record.childOff Cat K r i p o) →
        Record.LetterPlacedAt Cat K r leg cands ext extOK a (Record.childOff Cat K r i p o)) →
      (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
        ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).1, EntPlaced (𝐊) isDiscL (okD Cat K r extOK) Δ e) ∧
      (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
        ∀ e ∈ (ext i o (Record.letterSub Cat K r leg cands ext i o)).2,
          BEntPlaced (𝐊) isDiscL (okD Cat K r extOK) b e))
    (hw : WrapNodeAt Cat K r r.rootNode 0) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r r.rootNode = some Δ) {H : Type} [Group H] (outP : CExpr P.R.signature → H) :
    ∀ e ∈ (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1, ∃ u,
      compressedSub (flatten Cat r.program (Δ.term (𝐊))) (e.1 ++ e.2.2.1) = some (flatten Cat r.program u) ∧
      okD Cat K r extOK e.2.2.2.1 e.2.2.2.2 u ∧ LocD (𝐊) isDiscL Δ (e.1 ++ e.2.2.1) u e.2.2.2.2 ∧
      ∃ iD vbD l, PosAtL outP 1 (flatten Cat r.program (Δ.term (𝐊))) (flatten Cat r.program u)
        (compressedBase (flatten Cat r.program (Δ.term (𝐊))) (e.1 ++ e.2.2.1) 0) iD vbD l := by
  intro e he
  obtain ⟨u, hu, hok, hloc⟩ :=
    (Record.letterEs'_placed Cat K r leg cands ext extOK hleg hext r.rootNode 0 hw).1 Δ hΔ e he
  have hc := compressedSub_flatten (Cat := Cat) (ws := r.program) hu
  exact ⟨u, hc, hok, hloc, posAtL_of_compressedSub outP 1 hc⟩

end Root

end SymPlGH.Paper.Section14Composite
