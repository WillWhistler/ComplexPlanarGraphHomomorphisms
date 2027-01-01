module

public import SymPlGH.Paper.Section14PlusC1ArrBnd
public import SymPlGH.Paper.Section14PlusExprsPortShape

/-!
# The local tensors in the ports of the constructions (C1) have boundedly many parts (Section 14.10, Lemma 14.43)

In the printed proof of Lemma 14.43 a construction (C1) has one local tensor `Λ`, or none, and the local tensor in its
port is `Λ` with identities on the wires that pass it by and with cups. Here: every local tensor in the port of a
construction (C1) of the family of a disc has at most `3 w + 2` parts and identities (`LamBound`), `w` the number of
letters of its source and target. The discs that the constructions add keep the local tensors of the family
(`Disc.lamsIn_insertCup`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

section Generic

variable {W A : Type} (K : Kinds W A)

/-- The number of the parts and identities of a composite. -/
def Term.leaves : Term W A → ℕ
  | .atom _ => 1
  | .ident _ => 1
  | .comp f g => f.leaves + g.leaves
  | .tensor f g => f.leaves + g.leaves

/-- The number of the letters of the source and the target of a composite. -/
def Term.width (t : Term W A) : ℕ := (t.src K).length + (t.tgt K).length

/-- **A local tensor with boundedly many parts**: at most `3 w + 2` parts and identities, `w` the letters of its source
and target. -/
def LamBound (l : Term W A) : Prop := l.leaves ≤ 3 * Term.width K l + 2

variable (Q : Term W A → Prop)

/-- The local tensor in the port of a disc (C1), if any, has the property `Q`. -/
def Disc.LamOK (d : Disc W A) : Prop := ∀ p l b, d = .local p (some l) b → Q l

/-- **The local tensors in the ports of the family of a disc have the property `Q`.** -/
def Disc.LamsIn (Δ : Disc W A) : Prop := ∀ x ∈ Δ.family.map Prod.fst, Disc.LamOK Q x

/-- The local tensors in the ports of the families of the discs of a construction (C1) have the property `Q`. -/
def Body.LamsIn (b : Body W A) : Prop := ∀ x ∈ b.family.map Prod.fst, Disc.LamOK Q x

variable {Q}

theorem Body.lamsIn_nil : Body.LamsIn Q (.nil : Body W A) := fun x hx => by simp [Body.family] at hx

theorem Body.lamsIn_disc {d : Disc W A} {r : Body W A} :
    Body.LamsIn Q (.disc d r) ↔ Disc.LamsIn Q d ∧ Body.LamsIn Q r := by
  unfold Body.LamsIn Disc.LamsIn
  rw [fam_fst_disc]
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem Body.lamsIn_leg {w : List W} {r : Body W A} : Body.LamsIn Q (.leg w r) ↔ Body.LamsIn Q r := by
  unfold Body.LamsIn
  rw [fam_fst_leg]

theorem Disc.lamsIn_local {p : List W} {lam : Option (Term W A)} {b : Body W A} :
    Disc.LamsIn Q (.local p lam b) ↔ (∀ l, lam = some l → Q l) ∧ Body.LamsIn Q b := by
  unfold Disc.LamsIn Body.LamsIn
  rw [fam_fst_local]
  simp only [List.mem_cons, forall_eq_or_imp]
  refine and_congr_left fun _ => ⟨fun h l hl => h p l b (by rw [hl]), fun h p' l b' e => ?_⟩
  cases e
  exact h l rfl

theorem Disc.lamsIn_wrap {p X : List W} {chi : Term W A} {d : Disc W A} :
    Disc.LamsIn Q (.wrap p X chi d) ↔ Disc.LamsIn Q d := by
  unfold Disc.LamsIn
  rw [fam_fst_wrap]
  simp only [List.mem_cons, forall_eq_or_imp]
  exact ⟨fun h => h.2, fun h => ⟨(fun _ _ _ e => by cases e), h⟩⟩

theorem Disc.lamsIn_bend {X : List W} : Disc.LamsIn Q (.bend X : Disc W A) := by
  intro x hx
  simp only [Disc.family, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  intro _ _ _ e
  cases e

theorem Disc.lamsIn_pairing {d : Disc W A} {L Y R : List W} {pp : A} :
    Disc.LamsIn Q (.pairing d L Y R pp) ↔ Disc.LamsIn Q d := by
  unfold Disc.LamsIn
  rw [fam_fst_pairing]
  simp only [List.mem_cons, forall_eq_or_imp]
  exact ⟨fun h => h.2, fun h => ⟨(fun _ _ _ e => by cases e), h⟩⟩

theorem Disc.lamsIn_bendFront {q X : List W} {d : Disc W A} :
    Disc.LamsIn Q (.bendFront q d X) ↔ Disc.LamsIn Q d := by
  unfold Disc.LamsIn
  rw [fam_fst_bendFront]
  simp only [List.mem_cons, forall_eq_or_imp]
  exact ⟨fun h => h.2, fun h => ⟨(fun _ _ _ e => by cases e), h⟩⟩

theorem Disc.LamsIn.self {Δ : Disc W A} (h : Disc.LamsIn Q Δ) : Disc.LamOK Q Δ := h Δ (self_mem_fam_fst Δ)

theorem Disc.lamsIn_layer {p : List W} {t : Term W A} {Δ : Disc W A} (ht : Q t) (h : Disc.LamsIn Q Δ) :
    Disc.LamsIn Q (.local p (some t) (.disc Δ .nil)) :=
  Disc.lamsIn_local.mpr ⟨(fun l e => by cases e; exact ht), Body.lamsIn_disc.mpr ⟨h, Body.lamsIn_nil⟩⟩

mutual
/-- **A cup placed in a front keeps the local tensors of the family**: the discs that it adds have no local tensor in
their ports. -/
theorem Disc.lamsIn_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Disc.LamsIn Q Δ →
    Disc.LamsIn Q (Δ.insertCup K n X)
  | .local p lam b, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend,
          Body.lamsIn_disc.mpr ⟨h, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨h,
          Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_local.mpr ⟨(Disc.lamsIn_local.mp h).1,
          Body.lamsIn_insertCup b n X (Disc.lamsIn_local.mp h).2⟩
  | .wrap p Y chi d, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend,
          Body.lamsIn_disc.mpr ⟨h, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨h,
          Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_wrap.mpr (Disc.lamsIn_insertCup d _ X (Disc.lamsIn_wrap.mp h))
  | .bend Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend,
          Body.lamsIn_disc.mpr ⟨h, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨h,
          Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_wrap.mpr Disc.lamsIn_bend
  | .pairing d L Y R pp, n, X, h => by
      have hd := Disc.lamsIn_pairing.mp h
      unfold Disc.insertCup
      split_ifs
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend,
          Body.lamsIn_disc.mpr ⟨h, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨h,
          Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_pairing.mpr (Disc.lamsIn_insertCup d n X hd)
      · exact Disc.lamsIn_pairing.mpr (Disc.lamsIn_insertCup d _ X hd)
  | .bendFront q d Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend,
          Body.lamsIn_disc.mpr ⟨h, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨h,
          Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_nil⟩⟩⟩
      · exact Disc.lamsIn_bendFront.mpr (Disc.lamsIn_insertCup d n X (Disc.lamsIn_bendFront.mp h))

theorem Body.lamsIn_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), Body.LamsIn Q b →
    Body.LamsIn Q (b.insertCup K n X)
  | .nil, _, X, _ => by
      unfold Body.insertCup
      exact Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_nil⟩
  | .disc d r, n, X, h => by
      have h' := Body.lamsIn_disc.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.lamsIn_disc.mpr ⟨Disc.lamsIn_insertCup d n X h'.1, h'.2⟩
      · exact Body.lamsIn_disc.mpr ⟨h'.1, Body.lamsIn_insertCup r _ X h'.2⟩
  | .leg w r, n, X, h => by
      have h' := Body.lamsIn_leg.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.lamsIn_leg.mpr (Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_leg.mpr h'⟩)
      · exact Body.lamsIn_leg.mpr (Body.lamsIn_insertCup r _ X h')
end

theorem Disc.lamsIn_insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), Disc.LamsIn Q Δ →
    Disc.LamsIn Q (Δ.insertCups K n Xs)
  | _, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.lamsIn_insertCups _ _ Xs (Disc.lamsIn_insertCup K Δ n X h)

theorem Body.lamsIn_append : ∀ a b : Body W A, Body.LamsIn Q (a.append b) ↔ Body.LamsIn Q a ∧ Body.LamsIn Q b
  | .nil, b => by simp [Body.append, Body.lamsIn_nil]
  | .disc d r, b => by
      rw [Body.append, Body.lamsIn_disc, Body.lamsIn_disc, Body.lamsIn_append r b, and_assoc]
  | .leg w r, b => by
      rw [Body.append, Body.lamsIn_leg, Body.lamsIn_leg, Body.lamsIn_append r b]

end Generic


section Plus

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The number of the local tensors among the parts of a composite. -/
def portLocalCount : Term Letter (Piece P) → ℕ
  | .atom a => if a.kind = .local then 1 else 0
  | .ident _ => 0
  | .comp f g => portLocalCount f + portLocalCount g
  | .tensor f g => portLocalCount f + portLocalCount g

/-- **A local tensor in a port with boundedly many parts**: at most `3 w` parts and identities besides its local
tensors, `w` the letters of its source and target. -/
def LamPortBound (t : Term Letter (Piece P)) : Prop :=
  t.leaves ≤ 3 * Term.width (plusKinds Cat ws) t + portLocalCount t

variable {Cat ws}

theorem lamBound_of_portBound {t : Term Letter (Piece P)} (h : LamPortBound Cat ws t) (hc : portLocalCount t ≤ 2) :
    LamBound (plusKinds Cat ws) t := by
  unfold LamPortBound at h; unfold LamBound; omega

theorem portBound_tensor {f g : Term Letter (Piece P)} (hf : LamPortBound Cat ws f) (hg : LamPortBound Cat ws g) :
    LamPortBound Cat ws (.tensor f g) := by
  unfold LamPortBound Term.width at *
  simp only [Term.leaves, Term.src, Term.tgt, List.length_append, portLocalCount]
  omega

theorem lamBound_atom (a : Piece P) : LamBound (plusKinds Cat ws) (.atom a) := by
  unfold LamBound; simp only [Term.leaves]; omega

theorem lamBound_two {f g : Term Letter (Piece P)} (h : f.leaves + g.leaves = 2) :
    LamBound (plusKinds Cat ws) (.tensor f g) := by
  unfold LamBound; simp only [Term.leaves]; omega

theorem leaves_atom (a : Piece P) : (Term.atom a : Term Letter (Piece P)).leaves = 1 := rfl

theorem leaves_ident (w : Word) : (Term.ident w : Term Letter (Piece P)).leaves = 1 := rfl

theorem portBound_localAtom {a : Piece P} (ha : a.kind = .local) : LamPortBound Cat ws (.atom a) := by
  unfold LamPortBound; simp only [Term.leaves, portLocalCount, ha, ite_true]; omega

theorem portBound_cup {X : Word} (hX : X ≠ []) : LamPortBound Cat ws (.atom ((plusKinds Cat ws).cup X)) := by
  have h1 := List.length_pos_of_ne_nil hX
  unfold LamPortBound Term.width
  simp only [Term.leaves, Term.src, Term.tgt, (plusKinds Cat ws).tgt_cup, List.length_append]
  omega

theorem portBound_ident {w : Word} (hw : w ≠ []) : LamPortBound Cat ws (.ident w) := by
  have h1 := List.length_pos_of_ne_nil hw
  unfold LamPortBound Term.width
  simp only [Term.leaves, Term.src, Term.tgt]
  omega

theorem portBound_portCup {w X : Word} (n : ℕ) (hX : X ≠ []) :
    LamPortBound Cat ws
      (.tensor (.ident (w.take n)) (.tensor (.atom ((plusKinds Cat ws).cup X)) (.ident (w.drop n)))) := by
  have h1 := List.length_pos_of_ne_nil hX
  unfold LamPortBound Term.width
  simp only [Term.leaves, Term.src, Term.tgt, (plusKinds Cat ws).tgt_cup, List.length_append]
  omega

theorem portLocalCount_cup (X : Word) : portLocalCount (.atom ((plusKinds Cat ws).cup X)) = 0 := by
  simp [portLocalCount, plusKinds]

/-! ## The discs added by the constructions -/

variable (Cat ws)

theorem lamsIn_wrapItems {Q : Term Letter (Piece P) → Prop} : ∀ (Δ : Disc Letter (Piece P)) (l : List Item),
    Disc.LamsIn Q Δ → Disc.LamsIn Q (wrapItems Cat ws Δ l)
  | _, [], h => h
  | Δ, _ :: rest, h => lamsIn_wrapItems _ rest (Disc.lamsIn_wrap.mpr h)

theorem lamsIn_crossWraps {Q : Term Letter (Piece P) → Prop} (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)), Disc.LamsIn Q D → Disc.LamsIn Q (crossWraps Cat ws s rs D)
  | [], D, hD => hD
  | r :: rs, D, hD => Disc.lamsIn_wrap.mpr (lamsIn_crossWraps s rs D hD)

theorem lamsIn_atomLeg {p V : Word} {a : Piece P} :
    Disc.LamsIn (LamBound (plusKinds Cat ws)) (.local p (some (.atom a)) (.leg V .nil)) :=
  Disc.lamsIn_local.mpr ⟨fun l e => by cases e; exact lamBound_atom a, Body.lamsIn_leg.mpr Body.lamsIn_nil⟩

theorem lamsIn_detRead (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      Disc.LamsIn (LamBound (plusKinds Cat ws)) D
  | 0, p, j, G, D, hD => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, -, rfl⟩ := hD
      exact lamsIn_atomLeg Cat ws
  | d + 1, p, j, G, D, hD => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, -, D', hD', rfl⟩ := hD
      exact lamsIn_crossWraps Cat ws s _ _ (lamsIn_detRead leg i s k d xz.2 j _ D' hD')

theorem lamBound_eqDisc (s : Bool) (dup : CExpr P.R.signature) :
    LamBound (plusKinds Cat ws) (.tensor (.ident [Cat.colourLetter s true])
      (.tensor (.atom (dupCupPiece Cat ws s dup)) (.ident [Cat.colourLetter s false]))) := by
  unfold LamBound Term.width
  simp only [Term.leaves, Term.src, Term.tgt, List.length_append, List.length_cons, List.length_nil]
  omega

mutual
/-- **The local tensors of the discs of a detached tree** have boundedly many parts. -/
theorem lamsIn_detTree (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (D, j') → Disc.LamsIn (LamBound (plusKinds Cat ws)) D
  | .equality cs, j, G, D, j', hD => by
      simp only [detTree] at hD
      exact lamsIn_detForest leg i s cs j G D j' hD
  | .crossing _ p inv c, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      exact lamsIn_crossWraps Cat ws s _ _ (lamsIn_detTree leg i s c j _ dc.1 dc.2 hdc)
  | .readout _ k p d, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, -⟩ := hD
      exact lamsIn_detRead Cat ws leg i s k d p j G D' hD'
  | .corner _, j, G, D, j', hD => by simp [detTree] at hD

theorem lamsIn_detForest (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (D, j') → Disc.LamsIn (LamBound (plusKinds Cat ws)) D
  | .nil, j, G, D, j', hD => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD => by
      simp only [detForest] at hD
      exact lamsIn_detTree leg i s t j G D j' hD
  | .cons t (.cons t' rest), j, G, D, j', hD => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, -, tj, htj, rj, hrj, hDD⟩ := hD
      obtain ⟨rfl, -⟩ := Prod.mk.inj hDD
      exact Disc.lamsIn_local.mpr ⟨fun l e => by cases e; exact lamBound_eqDisc Cat ws s dup,
        Body.lamsIn_disc.mpr ⟨lamsIn_detForest leg i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj,
          Body.lamsIn_disc.mpr ⟨lamsIn_detTree leg i s t (j + 1) _ tj.1 tj.2 htj, Body.lamsIn_nil⟩⟩⟩
end

theorem lamsIn_detached (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) {m : Letter}
    {t : RTree} {G : List ℕ} {Δ : Disc Letter (Piece P)} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) :
    Disc.LamsIn (LamBound (plusKinds Cat ws)) Δ := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := hΔ
  exact Disc.lamsIn_layer (lamBound_atom _) (lamsIn_detTree Cat ws leg i _ t 2 G dt.1 dt.2 hdt)

theorem lamsIn_rotWraps {Q : Term Letter (Piece P) → Prop} (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (h : Disc.LamsIn Q Δ) : ∀ D, Disc.LamsIn Q (rotWraps Cat ws oR oL D Δ)
  | [] => h
  | q :: D => by
      have ih := lamsIn_rotWraps oR oL Δ h D
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      exact Disc.lamsIn_wrap.mpr ih

/-- **The local tensors of the family of the disc of a rotated form**: those of the family of the disc of the map, and
an inclusion or an adjoint beside an identity. -/
theorem lamsIn_rotDisc (oR oL : Option (RotSide P)) (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P))
    (hJ : Disc.LamsIn (LamBound (plusKinds Cat ws)) dJ) :
    Disc.LamsIn (LamBound (plusKinds Cat ws)) (rotDisc Cat ws oR oL c₁ c₂ dJ) := by
  unfold rotDisc
  refine Disc.lamsIn_pairing.mpr ?_
  have hR : Disc.LamsIn (LamBound (plusKinds Cat ws)) (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact hJ
    | some sp => exact Disc.lamsIn_layer (lamBound_two rfl) hJ
  have hL : Disc.LamsIn (LamBound (plusKinds Cat ws)) (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hR
    | some sp => exact Disc.lamsIn_layer (lamBound_two rfl) hR
  have hW := lamsIn_rotWraps Cat ws oR oL _ hL (rotPorts Cat ws c₁)
  have hIL : Disc.LamsIn (LamBound (plusKinds Cat ws)) (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hW
    | some sp => exact Disc.lamsIn_layer (lamBound_two rfl) hW
  cases oR with
  | none => exact hIL
  | some sp => exact Disc.lamsIn_layer (lamBound_two rfl) hIL

theorem lamsIn_rotMap (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    {legs : ℕ → Option (List Item × List Item)} {dJ : Option (Disc Letter (Piece P))}
    {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ)
    (hJ : ∀ Δ', dJ = some Δ' → Disc.LamsIn (LamBound (plusKinds Cat ws)) Δ') :
    Disc.LamsIn (LamBound (plusKinds Cat ws)) Δ := by
  obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, rfl, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    rotMapDisc_eq_some Cat ws leg hΔ
  exact lamsIn_rotDisc Cat ws oR oL cJ.1 cJ.2 dJ' (hJ dJ' rfl)

/-! ## The parts of a node -/

/-- **The local tensors of the parts of a node**: those of the family of its disc and of the discs that it puts into a
construction (C1) have boundedly many parts, and the local tensor in its port has the property `R`. -/
def NodeLams (R : Term Letter (Piece P) → Prop) (np : NodeParts P) : Prop :=
  (∀ Δ, np.disc = some Δ → Disc.LamsIn (LamBound (plusKinds Cat ws)) Δ) ∧
    (∀ b, np.body = some b → Body.LamsIn (LamBound (plusKinds Cat ws)) b) ∧ ∀ t, np.port = some t → R t

variable {Cat ws}

theorem nodeLams_none (R : Term Letter (Piece P) → Prop) : NodeLams Cat ws R ⟨none, none, none⟩ :=
  ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem nodeLams_discParts (R : Term Letter (Piece P) → Prop) {Δ : Disc Letter (Piece P)}
    (h : Disc.LamsIn (LamBound (plusKinds Cat ws)) Δ) : NodeLams Cat ws R (discParts Δ) :=
  ⟨(fun _ e => by cases e; exact h), (fun _ e => by cases e; exact Body.lamsIn_disc.mpr ⟨h, Body.lamsIn_nil⟩),
    (fun _ e => by cases e)⟩

theorem nodeLams_compParts (R : Term Letter (Piece P) → Prop) {na nm : NodeParts P}
    (hl : ∀ l, na.port = some l → LamBound (plusKinds Cat ws) l)
    (hm : ∀ b, nm.body = some b → Body.LamsIn (LamBound (plusKinds Cat ws)) b) :
    NodeLams Cat ws R (compParts Cat ws na nm) := by
  unfold compParts
  split
  · rename_i l b hl' hb
    split_ifs with h1
    · exact nodeLams_discParts R (Disc.lamsIn_local.mpr ⟨fun l' e => by cases e; exact hl l hl', hm b hb⟩)
    · exact nodeLams_none R
  · exact nodeLams_none R

theorem nodeLams_regroupParts (R : Term Letter (Piece P) → Prop) {na nb : NodeParts P} {T : Option (List Item)}
    (ha : ∀ Δ, na.disc = some Δ → Disc.LamsIn (LamBound (plusKinds Cat ws)) Δ)
    (hl : ∀ l, na.port = some l → LamBound (plusKinds Cat ws) l)
    (hb : ∀ b, nb.body = some b → Body.LamsIn (LamBound (plusKinds Cat ws)) b) :
    NodeLams Cat ws R (regroupParts Cat ws na nb T) := by
  unfold regroupParts
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases T with _ | T <;>
    try exact nodeLams_compParts R hl hb
  simp only
  split_ifs with h0
  · exact nodeLams_discParts R (ha Δ hd)
  · exact nodeLams_compParts R hl hb

end Plus

/-! ## The local tensors in the ports of the expressions -/

theorem portLocalsFrom_eq : ∀ (acc : List ℕ) (es : List ENode),
    portLocalsFrom acc es = foldApp (fun acc e => ENode.portLocals (fun j => acc.getD j 0) e) acc es
  | _, [] => rfl
  | acc, e :: rest => by
      rw [portLocalsFrom, portLocalsFrom_eq _ rest]
      rfl

theorem exprsPortLocals_eq {es : List ENode} {i : ℕ} (hi : i < es.length) :
    exprsPortLocals es i = ENode.portLocals (fun j => if j < i then exprsPortLocals es j else 0) es[i] := by
  unfold exprsPortLocals
  rw [portLocalsFrom_eq, foldApp_getD _ _ _ hi]
  congr 1
  funext j
  rw [getD_take]


section Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (r : Record)

set_option maxHeartbeats 1600000 in
/-- **The local tensors of the parts of the nodes** (Lemma 14.43, (C1)): when the node to which a map is applied and
the first map of every composite have at most one local tensor in their ports (`ExprsPortShape`), the local tensors in
the ports of the family of the disc of every node, and of the discs that it puts into a construction (C1), have
boundedly many parts (`LamBound`), and the local tensor in the port of a node has at most `3 w` parts and identities
besides its local tensors, as many as `exprsPortLocals` counts at most. -/
theorem Record.familyLams (hPS : ExprsPortShape r.exprs)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hne : ∀ p < r.program.length, Cat.flatW (r.program.word p) ≠ []) :
    ∀ i, i < r.exprs.length → NodeLams Cat r.program
      (fun t => LamPortBound Cat r.program t ∧ portLocalCount t ≤ exprsPortLocals r.exprs i)
      (Record.partsAt Cat leg K r i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have env : ∀ a, NodeLams Cat r.program
      (fun t => LamPortBound Cat r.program t ∧ portLocalCount t ≤ (if a < i then exprsPortLocals r.exprs a else 0))
      (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩) := by
    intro a
    by_cases ha : a < i
    · simp only [if_pos ha]; exact ih a ha (by omega)
    · simp only [if_neg ha]; exact nodeLams_none _
  have hmem : r.exprs[i] ∈ r.exprs := List.getElem_mem hi
  rw [partsAt_eq Cat leg K r i hi, exprsPortLocals_eq hi]
  generalize r.exprs[i] = e at hmem ⊢
  cases e with
  | fixed t s g =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
        · simp only [localParts, Option.some.injEq] at e; subst e; exact lamsIn_atomLeg Cat r.program
        · simp only [localParts, Option.some.injEq] at e; subst e
          exact Body.lamsIn_disc.mpr ⟨lamsIn_atomLeg Cat r.program, Body.lamsIn_nil⟩
        · simp only [localParts, Option.some.injEq] at e; subst e
          exact ⟨portBound_localAtom rfl, by simp [portLocalCount, localPiece, ENode.portLocals]⟩
      · exact nodeLams_none _
  | fixedMap t s g =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
        · simp only [localParts, Option.some.injEq] at e; subst e; exact lamsIn_atomLeg Cat r.program
        · simp only [localParts, Option.some.injEq] at e; subst e
          exact Body.lamsIn_disc.mpr ⟨lamsIn_atomLeg Cat r.program, Body.lamsIn_nil⟩
        · simp only [localParts, Option.some.injEq] at e; subst e
          exact ⟨portBound_localAtom rfl, by simp [portLocalCount, localPiece, ENode.portLocals]⟩
      · exact nodeLams_none _
  | cup p =>
      have hp : p < r.program.length := hbelow _ hmem
      refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
      · simp only [nodeParts, Option.some.injEq] at e; subst e; exact Disc.lamsIn_bend
      · simp only [nodeParts, Option.some.injEq] at e; subst e
        exact Body.lamsIn_disc.mpr ⟨Disc.lamsIn_bend, Body.lamsIn_nil⟩
      · simp only [nodeParts, Option.some.injEq] at e; subst e
        exact ⟨portBound_cup (hne p hp), by rw [portLocalCount_cup]; exact Nat.zero_le _⟩
  | ident p =>
      have hp : p < r.program.length := hbelow _ hmem
      refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
      · simp [nodeParts] at e
      · simp only [nodeParts, Option.some.injEq] at e; subst e; exact Body.lamsIn_leg.mpr Body.lamsIn_nil
      · simp only [nodeParts, Option.some.injEq] at e; subst e
        exact ⟨portBound_ident (hne p hp), by simp [portLocalCount]⟩
  | juxt a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_, fun t' e => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨(env a).1 da hda,
          Body.lamsIn_disc.mpr ⟨(env b).1 db hdb, Body.lamsIn_nil⟩⟩⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        exact (Body.lamsIn_append _ _).mpr ⟨(env a).2.1 ba hba, (env b).2.1 bb' hbb⟩
      · simp [nodeParts] at e
  | mtensor a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_, fun t' e => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        exact Disc.lamsIn_local.mpr ⟨(fun _ e => by cases e), Body.lamsIn_disc.mpr ⟨(env a).1 da hda,
          Body.lamsIn_disc.mpr ⟨(env b).1 db hdb, Body.lamsIn_nil⟩⟩⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        exact (Body.lamsIn_append _ _).mpr ⟨(env a).2.1 ba hba, (env b).2.1 bb' hbb⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨pa, hpa, pb, hpb, rfl⟩ := e
        obtain ⟨h1, h2⟩ := (env a).2.2 pa hpa
        obtain ⟨h3, h4⟩ := (env b).2.2 pb hpb
        refine ⟨portBound_tensor h1 h3, ?_⟩
        simp only [portLocalCount, ENode.portLocals]
        omega
  | placeCup p a n =>
      have hp : p < r.program.length := hbelow _ hmem
      simp only [nodeParts]
      split
      · refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨da, hda, rfl⟩ := e
          exact Disc.lamsIn_insertCups _ _ _ _ ((env a).1 da hda)
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨da, hda, rfl⟩ := e
          exact Body.lamsIn_disc.mpr ⟨Disc.lamsIn_insertCups _ _ _ _ ((env a).1 da hda), Body.lamsIn_nil⟩
        · simp only [Option.bind_eq_some_iff] at e
          obtain ⟨t0, -, e⟩ := e
          unfold portCup at e
          split at e
          · simp only [Option.some.injEq] at e
            subst e
            exact ⟨portBound_portCup _ (hne p hp), by simp [portLocalCount, plusKinds]⟩
          · cases e
      · exact nodeLams_none _
  | rotate a k =>
      simp only [nodeParts]
      split
      · next da c hda hc =>
        exact nodeLams_discParts _ (Disc.lamsIn_pairing.mpr
          (lamsIn_wrapItems Cat r.program da c.1 ((env a).1 da hda)))
      · exact nodeLams_none _
  | close a n p =>
      simp only [nodeParts]
      split
      · next da c hda hc =>
        exact nodeLams_discParts _ (Disc.lamsIn_pairing.mpr ((env a).1 da hda))
      · exact nodeLams_none _
  | apply mm a =>
      simp only [nodeParts]
      refine nodeLams_compParts _ (fun l hl => ?_) (env mm).2.1
      obtain ⟨h1, h2⟩ := (env a).2.2 l hl
      have h3 := hPS.applies mm a hmem
      refine lamBound_of_portBound h1 ?_
      split_ifs at h2 <;> omega
  | mcomp a mm =>
      simp only [nodeParts]
      refine nodeLams_regroupParts _ (env a).1 (fun l hl => ?_) (env mm).2.1
      obtain ⟨h1, h2⟩ := (env a).2.2 l hl
      have h3 := hPS.comps a mm hmem
      refine lamBound_of_portBound h1 ?_
      split_ifs at h2 <;> omega
  | scalar c0 a =>
      simp only [nodeParts, ENode.portLocals]
      exact env a
  | bend a k =>
      simp only [nodeParts]
      split
      · next da c hda hc =>
        exact nodeLams_discParts _ (Disc.lamsIn_local.mpr ⟨(fun l e => by cases e; exact lamBound_two rfl),
          Body.lamsIn_leg.mpr (Body.lamsIn_disc.mpr ⟨(env a).1 da hda, Body.lamsIn_nil⟩)⟩)
      · exact nodeLams_none _
  | detached t w =>
      simp only [nodeParts]
      split
      · split
        · next Δ hΔ => exact nodeLams_discParts _ (lamsIn_detached Cat r.program _ _ hΔ)
        · exact nodeLams_none _
      · exact nodeLams_none _
  | rotMap tR tL j k =>
      simp only [nodeParts]
      split
      · next Δ hΔ => exact nodeLams_discParts _ (lamsIn_rotMap Cat r.program leg K hΔ (env j).1)
      · exact nodeLams_none _
  | transport _ _ _ => simp only [nodeParts]; exact nodeLams_none _

/-- **The local tensors in the ports of the family of the disc of a node have boundedly many parts.** -/
theorem Record.discAt_lamsIn (hPS : ExprsPortShape r.exprs)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hne : ∀ p < r.program.length, Cat.flatW (r.program.word p) ≠ []) {i : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) : Disc.LamsIn (LamBound (plusKinds Cat r.program)) Δ :=
  (Record.familyLams Cat leg K r hPS hbelow hne i (Record.lt_of_partsAt_disc Cat leg K r hΔ)).1 Δ hΔ

end Record


section Seam

variable {W A : Type} {K : Kinds W A} {Q₂ : Term W A → Term W A → Prop} {Q : Term W A → Prop}

mutual
/-- **Inserting seams keeps the local tensors of the family**, when the two local tensors of each seam have the
property. -/
theorem SeamRel2.lamsIn (hQ : ∀ l₁ l₂, Q₂ l₁ l₂ → Q l₁ ∧ Q l₂) :
    ∀ {d' d : Disc W A}, SeamRel2 K Q₂ d' d → Disc.LamsIn Q d → Disc.LamsIn Q d'
  | _, _, .local p lam hb, h => Disc.lamsIn_local.mpr ⟨(Disc.lamsIn_local.mp h).1,
      BodyRel2.lamsIn hQ hb (Disc.lamsIn_local.mp h).2⟩
  | _, _, .wrap p X chi hd, h => Disc.lamsIn_wrap.mpr (SeamRel2.lamsIn hQ hd (Disc.lamsIn_wrap.mp h))
  | _, _, .bend X, h => h
  | _, _, .pairing L Y R pp hd, h => Disc.lamsIn_pairing.mpr (SeamRel2.lamsIn hQ hd (Disc.lamsIn_pairing.mp h))
  | _, _, .bendFront p X hd, h => Disc.lamsIn_bendFront.mpr (SeamRel2.lamsIn hQ hd (Disc.lamsIn_bendFront.mp h))
  | _, _, .seam p p₁ l₁ l₂ hd hl _, h => by
      have hq := hQ l₁ l₂ hl.2.2.2.2.2.2.2.2.2.2.2
      exact Disc.lamsIn_layer hq.1 (Disc.lamsIn_layer hq.2 (SeamRel2.lamsIn hQ hd h))

theorem BodyRel2.lamsIn (hQ : ∀ l₁ l₂, Q₂ l₁ l₂ → Q l₁ ∧ Q l₂) :
    ∀ {b' b : Body W A}, BodyRel2 K Q₂ b' b → Body.LamsIn Q b → Body.LamsIn Q b'
  | _, _, .nil, h => h
  | _, _, .disc hd hr, h => Body.lamsIn_disc.mpr ⟨SeamRel2.lamsIn hQ hd (Body.lamsIn_disc.mp h).1,
      BodyRel2.lamsIn hQ hr (Body.lamsIn_disc.mp h).2⟩
  | _, _, .leg w hr, h => Body.lamsIn_leg.mpr (BodyRel2.lamsIn hQ hr (Body.lamsIn_leg.mp h))
end

end Seam

section SeamPlus

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (rotAt : ℕ → Prop)

/-- The two local tensors of a seam, a part of a rotated form beside an identity, have boundedly many parts. -/
theorem seamPairR_lamBound {l₁ l₂ : Term Letter (Piece P)} (h : SeamPairR Cat ws leg rotAt l₁ l₂) :
    LamBound (plusKinds Cat ws) l₁ ∧ LamBound (plusKinds Cat ws) l₂ := by
  obtain ⟨w, a₁, a₂, -, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨lamBound_two rfl, lamBound_two rfl⟩
  · exact ⟨lamBound_two rfl, lamBound_two rfl⟩

/-- **The local tensors in the ports of the family of the disc with seams of a node have boundedly many parts**,
when those of the disc of the node have. -/
theorem discAt'_lamsIn (K : RecordKit) (r : Record) (cands : Bool → List Letter)
    (hS : SeamWiresExist Cat r.program cands) (i : ℕ) {Δ' : Disc Letter (Piece P)}
    (hΔ' : Record.discAt' Cat leg cands K r i = some Δ')
    (hD : ∀ Δ, Record.discAt Cat leg K r i = some Δ → Disc.LamsIn (LamBound (plusKinds Cat r.program)) Δ) :
    Disc.LamsIn (LamBound (plusKinds Cat r.program)) Δ' := by
  have hrel := discAt'_relR Cat leg cands K r hS i
  rw [hΔ'] at hrel
  rcases orel_elim hrel with ⟨h1, -⟩ | ⟨a', Δ, h1, hΔ, hr⟩
  · cases h1
  cases h1
  exact SeamRel2.lamsIn (fun l₁ l₂ h => seamPairR_lamBound Cat r.program leg (Record.RotAt r) h) hr (hD Δ hΔ)

end SeamPlus

end SymPlGH.Paper.Section14Composite
