module

public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# (R1): every run of the expansion has exactly one start

The expansions of a record with two choices of the leaves at the legs agree leaf by leaf, except at the legs
(`LegRel`, `plusWithG_legRel`): every other leaf is one that the expansion writes for itself (`PlainLeaf`: a local
tensor, an identity, a bend, a crossing of undualized ports, a reader or a selection). So the readers of
`Record.plusWith Cat starts K r` stand exactly at the markers of `Record.plusTagged Cat K r` whose legs `starts` names,
other than the outputs read forwards, where the expansion selects the label (`read_iff_marker`, `select_iff_marker`).

**(R1)** (`runs_R1`): when no run is closed (`Record.RunsArcs`), every run with an auxiliary leg has exactly one
leg named by `Record.runStarts`, so that in `Record.plusWith Cat (Record.runStarts Cat K r) K r` every such run carries
exactly one reader (a reader leaf, or the selection at an output read forwards), and every reader leaf stands at an
auxiliary leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Expressions that agree except at the legs -/

section Rel

variable {n : ℕ} {S : CouponSignature n}

/-- **A leaf that the expansion writes for itself**: a local tensor, an identity, a bend, a crossing whose source
port is not dualized, a reader, or a selection. -/
def PlainLeaf : CExpr S → Prop
  | .occ _ => True
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .table _ s _ => s.2 = false
  | .select _ => True
  | .read _ => True
  | _ => False

/-- A leaf: neither a composite nor a tensor product. -/
def IsLeaf : CExpr S → Prop
  | .comp _ _ => False
  | .tensor _ _ => False
  | _ => True

/-- **Two expressions that agree except at the legs**, where they are related by `R`. -/
inductive LegRel (R : CExpr S → CExpr S → Prop) : CExpr S → CExpr S → Prop
  | plain {c : CExpr S} : PlainLeaf c → LegRel R c c
  | leg {c d : CExpr S} : R c d → LegRel R c d
  | comp {f g f' g' : CExpr S} : LegRel R f f' → LegRel R g g' → LegRel R (.comp f g) (.comp f' g')
  | tensor {f g f' g' : CExpr S} : LegRel R f f' → LegRel R g g' → LegRel R (.tensor f g) (.tensor f' g')

theorem leavesFrom_leaf {c : CExpr S} (h : IsLeaf c) (o : ℕ) : leavesFrom c o = [(o, c)] ∧ leafCount c = 1 := by
  cases c <;> simp_all [IsLeaf, leavesFrom, leafCount]

/-- **The leaves of two expressions that agree except at the legs**, side by side. -/
theorem LegRel.leaves {R : CExpr S → CExpr S → Prop} (hR : ∀ c d, R c d → IsLeaf c ∧ IsLeaf d) :
    ∀ {c d : CExpr S}, LegRel R c d → ∀ o, leafCount c = leafCount d ∧
      List.Forall₂ (fun e e' => e.1 = e'.1 ∧ ((e.2 = e'.2 ∧ PlainLeaf e.2) ∨ R e.2 e'.2))
        (leavesFrom c o) (leavesFrom d o)
  | _, _, .plain (c := c) h, o => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [(leavesFrom_leaf hl o).1]
      exact ⟨rfl, List.Forall₂.cons ⟨rfl, Or.inl ⟨rfl, h⟩⟩ List.Forall₂.nil⟩
  | _, _, .leg (c := c) (d := d) h, o => by
      obtain ⟨hc, hd⟩ := hR c d h
      rw [(leavesFrom_leaf hc o).1, (leavesFrom_leaf hd o).1, (leavesFrom_leaf hc o).2, (leavesFrom_leaf hd o).2]
      exact ⟨rfl, List.Forall₂.cons ⟨rfl, Or.inr h⟩ List.Forall₂.nil⟩
  | _, _, .comp hf hg, o => by
      obtain ⟨h1, h2⟩ := LegRel.leaves hR hf o
      obtain ⟨h3, h4⟩ := LegRel.leaves hR hg (o + leafCount _)
      refine ⟨by simp [leafCount, h1, h3], ?_⟩
      simp only [leavesFrom]
      rw [← h1]
      exact List.rel_append h2 h4
  | _, _, .tensor hf hg, o => by
      obtain ⟨h1, h2⟩ := LegRel.leaves hR hf o
      obtain ⟨h3, h4⟩ := LegRel.leaves hR hg (o + leafCount _)
      refine ⟨by simp [leafCount, h1, h3], ?_⟩
      simp only [leavesFrom]
      rw [← h1]
      exact List.rel_append h2 h4

/-- **An expression with no leg**: all its leaves are written by the expansion for itself. -/
def AllPlain : CExpr S → Prop
  | .comp f g => AllPlain f ∧ AllPlain g
  | .tensor f g => AllPlain f ∧ AllPlain g
  | c => PlainLeaf c

theorem LegRel.of_allPlain {R : CExpr S → CExpr S → Prop} : ∀ {c : CExpr S}, AllPlain c → LegRel R c c
  | .comp _ _, h => .comp (LegRel.of_allPlain h.1) (LegRel.of_allPlain h.2)
  | .tensor _ _, h => .tensor (LegRel.of_allPlain h.1) (LegRel.of_allPlain h.2)
  | .occ _, h => .plain h
  | .read _, h => .plain h
  | .table _ _ _, h => .plain h
  | .identity _, h => .plain h
  | .cup _, h => .plain h
  | .cap _, h => .plain h
  | .select _, h => .plain h

theorem orel_bind {α β γ δ : Type} {A : α → β → Prop} {B : γ → δ → Prop} {x : Option α} {y : Option β}
    {f : α → Option γ} {g : β → Option δ} (h : Option.Rel A x y) (hf : ∀ a b, A a b → Option.Rel B (f a) (g b)) :
    Option.Rel B (x.bind f) (y.bind g) := by
  cases h with
  | some h => exact hf _ _ h
  | none => exact .none

theorem orel_map {α β γ δ : Type} {A : α → β → Prop} {B : γ → δ → Prop} {x : Option α} {y : Option β}
    {f : α → γ} {g : β → δ} (h : Option.Rel A x y) (hf : ∀ a b, A a b → B (f a) (g b)) :
    Option.Rel B (x.map f) (y.map g) := by
  cases h with
  | some h => exact .some (hf _ _ h)
  | none => exact .none

theorem orel_eq_bind {α γ δ : Type} {B : γ → δ → Prop} (x : Option α) {f : α → Option γ} {g : α → Option δ}
    (hf : ∀ a, Option.Rel B (f a) (g a)) : Option.Rel B (x.bind f) (x.bind g) := by
  cases x with
  | some a => exact hf a
  | none => exact .none

theorem orel_eq_map {α γ δ : Type} {B : γ → δ → Prop} (x : Option α) {f : α → γ} {g : α → δ}
    (hf : ∀ a, B (f a) (g a)) : Option.Rel B (x.map f) (x.map g) := by
  cases x with
  | some a => exact .some (hf a)
  | none => exact .none

theorem forall₂_getD {α β : Type} {A : α → β → Prop} :
    ∀ {l : List (Option α)} {l' : List (Option β)}, List.Forall₂ (Option.Rel A) l l' → ∀ j,
      Option.Rel A (l.getD j none) (l'.getD j none)
  | _, _, .nil, _ => by simp
  | _, _, .cons h _, 0 => by simpa using h
  | _, _, .cons _ t, j + 1 => by simpa using forall₂_getD t j

theorem orel_getD {R : CExpr S → CExpr S → Prop} {x y : Option (CExpr S)} (h : Option.Rel (LegRel R) x y)
    {d : CExpr S} (hd : LegRel R d d) : LegRel R (x.getD d) (y.getD d) := by
  cases h with
  | some h => exact h
  | none => exact hd

theorem forall₂_mem_right_r1 {α β : Type} {A : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ A l l' → ∀ {b : β}, b ∈ l' → ∃ a ∈ l, A a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons (a := a) hab t, b, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, List.mem_cons_self .., hab⟩
      · obtain ⟨a', ha', h'⟩ := forall₂_mem_right_r1 t h
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem forall₂_mem_left_r1 {α β : Type} {A : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ A l l' → ∀ {a : α}, a ∈ l → ∃ b ∈ l', A a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons (b := b) hab t, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨b, List.mem_cons_self .., hab⟩
      · obtain ⟨b', hb', h'⟩ := forall₂_mem_left_r1 t h
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end Rel

/-! ## The expansions with two choices of the leaves at the legs -/

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

section Plain

theorem allPlain_idPorts : ∀ ps : List (ℕ × Bool), AllPlain (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨trivial, allPlain_idPorts (q :: ps)⟩

theorem allPlain_cupPorts : ∀ ps : List (ℕ × Bool), AllPlain (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨trivial, trivial, allPlain_cupPorts (q :: ps), trivial⟩

theorem allPlain_capPorts : ∀ ps : List (ℕ × Bool), AllPlain (Cat.capPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨⟨allPlain_idPorts Cat ws _, trivial, allPlain_idPorts Cat ws _⟩, allPlain_capPorts (q :: ps)⟩

theorem allPlain_crossP (s c : Bool) (p : ℕ × Bool) : AllPlain (Cat.crossProgram ws s c p) := rfl

theorem allPlain_crossPinv (s c : Bool) (p : ℕ × Bool) : AllPlain (Cat.crossPinv ws s c p) :=
  ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, allPlain_crossP Cat ws s c _, trivial⟩, trivial, trivial, trivial⟩

theorem allPlain_crossLeft1 (s c : Bool) (p : ℕ × Bool) : AllPlain (Cat.crossLeft1 ws s c p) :=
  allPlain_crossP Cat ws s c p

theorem allPlain_crossRight1 (s c : Bool) (p : ℕ × Bool) : AllPlain (Cat.crossRight1 ws s c p) :=
  allPlain_crossPinv Cat ws s c p

theorem allPlain_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), AllPlain (Cat.crossLeftRev ws s c ps)
  | [] => trivial
  | q :: rest => ⟨⟨allPlain_idPorts Cat ws _, allPlain_crossLeft1 Cat ws s c q⟩, allPlain_crossLeftRev s c rest, trivial⟩

theorem allPlain_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : AllPlain (Cat.crossLeft ws s c ps) :=
  allPlain_crossLeftRev Cat ws s c _

theorem allPlain_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), AllPlain (Cat.crossRight ws s c ps)
  | [] => trivial
  | p :: rest => ⟨⟨allPlain_crossRight1 Cat ws s c p, allPlain_idPorts Cat ws _⟩, trivial, allPlain_crossRight s c rest⟩

theorem allPlain_transB (a : ℕ × Bool) (M : ℕ) : AllPlain (Cat.transB ws a M) := ⟨rfl, trivial, trivial⟩

theorem allPlain_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), AllPlain (Cat.transF ws D M)
  | [], _ => trivial
  | [a], M => allPlain_transB Cat ws a M
  | a :: b :: L, M => ⟨⟨trivial, allPlain_transF (b :: L) M⟩, allPlain_transB Cat ws a _, allPlain_idPorts Cat ws _⟩

/-- **The side of a rotation is written alike** in two expansions whose given expressions agree except at the legs. -/
theorem sideE_legRel {R : CExpr P.R.signature → CExpr P.R.signature → Prop} (D : List (ℕ × Bool)) (ok : Bool)
    (wires tgtWires : List Item) {x x' : CExpr P.R.signature} (h : LegRel R x x') :
    LegRel R (Cat.sideE ws D ok wires tgtWires x) (Cat.sideE ws D ok wires tgtWires x') := by
  have hp := fun c (hc : AllPlain c) => (LegRel.of_allPlain (R := R) hc)
  unfold PlusCatalogue.sideE PlusCatalogue.sideCore
  cases ok
  · exact h
  · simp only [ite_true]
    split
    · exact hp _ (allPlain_idPorts Cat ws D)
    · split
      · split_ifs
        · exact hp _ ⟨⟨trivial, allPlain_idPorts Cat ws D, trivial⟩, ⟨trivial, allPlain_transF Cat ws D _, trivial⟩,
            trivial, allPlain_idPorts Cat ws D, trivial⟩
        · exact h
      · split_ifs
        · exact hp _ ⟨⟨allPlain_cupPorts Cat ws D, trivial, allPlain_idPorts Cat ws D⟩,
            ⟨allPlain_idPorts Cat ws D, allPlain_transF Cat ws _ _, allPlain_idPorts Cat ws D⟩,
            allPlain_idPorts Cat ws D, trivial, allPlain_capPorts Cat ws D⟩
        · exact h
      · exact h
    · exact h

end Plain

variable (leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The legs of the two choices, side by side. -/
def LegPair (c d : CExpr P.R.signature) : Prop := ∃ i j o a, c = leg₁ i j o a ∧ d = leg₂ i j o a

/-- Closes the goals `LegRel` of the parts that the two expansions write alike. -/
macro "legrel" : tactic => `(tactic| repeat' (first
  | assumption
  | exact LegRel.of_allPlain (allPlain_idPorts _ _ _)
  | exact LegRel.of_allPlain (allPlain_cupPorts _ _ _)
  | exact LegRel.of_allPlain (allPlain_capPorts _ _ _)
  | exact LegRel.of_allPlain (allPlain_crossLeft _ _ _ _ _)
  | exact LegRel.of_allPlain (allPlain_crossRight _ _ _ _ _)
  | exact sideE_legRel _ _ _ _ _ _ (by assumption)
  | apply sideE_legRel
  | exact LegRel.plain trivial
  | exact LegRel.plain rfl
  | apply LegRel.comp
  | apply LegRel.tensor))

variable {leg₁ leg₂}

theorem readsAt_legRel {lg₁ lg₂ : ℕ → Letter → CExpr P.R.signature} {R : CExpr P.R.signature → CExpr P.R.signature → Prop}
    (h : ∀ o a, R (lg₁ o a) (lg₂ o a)) :
    ∀ (offset : ℕ) (w : Word), LegRel R (Cat.readsAt ws lg₁ offset w) (Cat.readsAt ws lg₂ offset w)
  | _, [] => .plain trivial
  | offset, _ :: rest => .tensor (.leg (h offset _)) (readsAt_legRel h (offset + 1) rest)

theorem occAt_legRel (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Option.Rel (LegRel (LegPair leg₁ leg₂)) (Cat.occAt ws leg₁ i j k u v) (Cat.occAt ws leg₂ i j k u v) := by
  unfold PlusCatalogue.occAt
  refine orel_eq_map k fun k => ?_
  unfold PlusCatalogue.wrapOcc
  have h : ∀ o a, LegPair leg₁ leg₂ (leg₁ i j o a) (leg₂ i j o a) := fun o a => ⟨i, j, o, a, rfl, rfl⟩
  exact .comp (readsAt_legRel Cat ws h 0 u) (.comp (.plain trivial) (readsAt_legRel Cat ws h u.length v))

theorem occSelAt_legRel (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Option.Rel (LegRel (LegPair leg₁ leg₂)) (Cat.occSelAt ws leg₁ i j k u v) (Cat.occSelAt ws leg₂ i j k u v) :=
  occAt_legRel Cat ws i j k u v

theorem readoutMap_legRel (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j : ℕ),
    Option.Rel (LegRel (LegPair leg₁ leg₂)) (Cat.readoutMap ws leg₁ i s k d p j) (Cat.readoutMap ws leg₂ i s k d p j)
  | 0, _, j => occSelAt_legRel Cat ws i j _ _ _
  | d + 1, p, j => by
      simp only [PlusCatalogue.readoutMap]
      refine orel_eq_bind _ fun xz => orel_map (readoutMap_legRel i s k d xz.2 j) fun a b h => ?_
      legrel

/-- The relation of the trees: the maps agree except at the legs, the counters are equal. -/
def TreeRel (R : CExpr P.R.signature → CExpr P.R.signature → Prop) (a b : CExpr P.R.signature × ℕ) : Prop :=
  LegRel R a.1 b.1 ∧ a.2 = b.2

mutual
theorem treeMap_legRel (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ),
    Option.Rel (TreeRel (LegPair leg₁ leg₂)) (Cat.treeMap ws leg₁ i s t j) (Cat.treeMap ws leg₂ i s t j)
  | .equality cs, j => by
      simp only [PlusCatalogue.treeMap]
      exact forestMap_legRel i s cs j
  | .crossing _ p inv c, j => by
      simp only [PlusCatalogue.treeMap]
      refine orel_map (treeMap_legRel i s c j) fun a b h => ⟨?_, h.2⟩
      have h1 := h.1
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> legrel
  | .readout _ k p d, j => by
      simp only [PlusCatalogue.treeMap]
      exact orel_map (readoutMap_legRel Cat ws i s k d p j) fun a b h => ⟨h, rfl⟩
  | .corner _, _ => by
      simp only [PlusCatalogue.treeMap]
      exact .none

theorem forestMap_legRel (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    Option.Rel (TreeRel (LegPair leg₁ leg₂)) (Cat.forestMap ws leg₁ i s cs j) (Cat.forestMap ws leg₂ i s cs j)
  | .nil, _ => by
      simp only [PlusCatalogue.forestMap]
      exact .none
  | .cons t .nil, j => by
      simp only [PlusCatalogue.forestMap]
      exact treeMap_legRel i s t j
  | .cons t (.cons t' rest), j => by
      simp only [PlusCatalogue.forestMap]
      refine orel_bind (occAt_legRel Cat ws i j _ _ _) fun dup dup' hd =>
        orel_bind (treeMap_legRel i s t (j + 1)) fun tj tj' ht => ?_
      rw [← ht.2]
      exact orel_map (forestMap_legRel i s (.cons t' rest) tj.2) fun a b h => ⟨.comp hd (.tensor h.1 ht.1), h.2⟩
end

variable (K : RecordKit)

theorem nodePlus_legRel (legs : ℕ → Option (List Item × List Item))
    {env₁ env₂ : ℕ → Option (CExpr P.R.signature)}
    (henv : ∀ j, Option.Rel (LegRel (LegPair leg₁ leg₂)) (env₁ j) (env₂ j)) (i : ℕ) (e : ENode) :
    Option.Rel (LegRel (LegPair leg₁ leg₂)) (Cat.nodePlus ws leg₁ K legs env₁ i e)
      (Cat.nodePlus ws leg₂ K legs env₂ i e) := by
  cases e with
  | fixed t s g => exact occSelAt_legRel Cat ws i 0 _ _ _
  | fixedMap t s g => exact occSelAt_legRel Cat ws i 0 _ _ _
  | cup p => exact .some (.plain trivial)
  | ident p => exact .some (.plain trivial)
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus]
      exact orel_bind (henv tR) fun xR xR' hR => orel_bind (henv tL) fun xL xL' hL => orel_bind (henv j) fun xJ xJ' hJ =>
        orel_eq_bind _ fun lR => orel_eq_bind _ fun lL => orel_eq_bind _ fun lJ => orel_eq_bind _ fun cJ =>
          orel_eq_bind _ fun cR => orel_eq_bind _ fun cL => orel_eq_bind _ fun cLt => orel_eq_map _ fun cRt => by legrel
  | juxt a b => exact orel_bind (henv a) fun x x' hx => orel_map (henv b) fun y y' hy => .tensor hx hy
  | mtensor a b => exact orel_bind (henv a) fun x x' hx => orel_map (henv b) fun y y' hy => .tensor hx hy
  | apply m a => exact orel_bind (henv a) fun x x' hx => orel_map (henv m) fun y y' hy => .comp hx hy
  | mcomp a b => exact orel_bind (henv a) fun x x' hx => orel_map (henv b) fun y y' hy => .comp hx hy
  | scalar c a => exact henv a
  | placeCup p a m =>
      simp only [PlusCatalogue.nodePlus]
      exact orel_bind (henv a) fun x x' hx => orel_eq_bind _ fun la => orel_eq_map _ fun c => by legrel
  | rotate a m =>
      simp only [PlusCatalogue.nodePlus]
      exact orel_bind (henv a) fun x x' hx => orel_eq_bind _ fun la => orel_eq_map _ fun c => by legrel
  | close a m p =>
      simp only [PlusCatalogue.nodePlus]
      exact orel_bind (henv a) fun x x' hx => orel_eq_bind _ fun la => orel_eq_bind _ fun c =>
        orel_eq_map _ fun d => by legrel
  | bend a m =>
      simp only [PlusCatalogue.nodePlus]
      exact orel_bind (henv a) fun x x' hx => orel_eq_bind _ fun la => orel_eq_map _ fun c => by legrel
  | transport p w inv =>
      simp only [PlusCatalogue.nodePlus]
      split
      · split
        · split
          · exact .some (by legrel)
          · exact .some (by legrel)
        · exact .none
      · split
        · exact .some (by legrel)
        · exact .none
      · exact .none
  | detached t w =>
      simp only [PlusCatalogue.nodePlus]
      cases hL : (K.detached t ws w).src with
      | nil => simp only [hL]; exact .none
      | cons m L =>
      cases L with
      | cons m' L => simp only [hL]; exact .none
      | nil =>
        simp only [hL]
        refine orel_bind (occAt_legRel Cat ws i 0 _ _ _) fun incl incl' hi =>
          orel_bind (occAt_legRel Cat ws i 1 _ _ _) fun one one' ho =>
            orel_bind (treeMap_legRel Cat ws i _ t 2) fun tm tm' ht => ?_
        rw [← ht.2]
        refine orel_bind (occAt_legRel Cat ws i tm.2 _ _ _) fun two two' htw => orel_eq_map _ fun l => ?_
        have h1 := ht.1
        legrel

theorem plusFrom_legRel (legs : ℕ → Option (List Item × List Item)) :
    ∀ (es : List ENode) (i : ℕ) {acc₁ acc₂ : List (Option (CExpr P.R.signature))},
      List.Forall₂ (Option.Rel (LegRel (LegPair leg₁ leg₂))) acc₁ acc₂ →
      List.Forall₂ (Option.Rel (LegRel (LegPair leg₁ leg₂)))
        (Cat.plusFrom ws leg₁ K legs i acc₁ es) (Cat.plusFrom ws leg₂ K legs i acc₂ es)
  | [], _, _, _, h => h
  | e :: rest, i, acc₁, acc₂, h => by
      simp only [PlusCatalogue.plusFrom]
      exact plusFrom_legRel legs rest (i + 1)
        (List.rel_append h (List.Forall₂.cons (nodePlus_legRel Cat ws K legs (forall₂_getD h) i e) List.Forall₂.nil))

/-- **The expansions of a record with two choices of the leaves at the legs agree except at the legs.** -/
theorem plusWithG_legRel (r : Record) :
    LegRel (LegPair leg₁ leg₂) (Record.plusWithG Cat leg₁ K r).2 (Record.plusWithG Cat leg₂ K r).2 := by
  unfold Record.plusWithG
  exact orel_getD (forall₂_getD (plusFrom_legRel Cat r.program (leg₁ := leg₁) (leg₂ := leg₂) K (r.exprLegs K) r.exprs
    0 List.Forall₂.nil) r.rootNode) (.plain trivial)

end SymPlGH.Paper.Section14Record
