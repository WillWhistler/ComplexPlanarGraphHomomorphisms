module

public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordPlusEntryWalkShape

/-!
# The leaves of the expansion

Every leaf of the expansion `D⁺` (`Record.plusWithG`, with legs whose leaves are of this kind) is no layer of readers
and every table coupon at a leaf is a crossing or a transport of the catalogue (`plusWithG_good`,
`plusWith_leaves`): the only tables that the expansion writes are the crossings `crossProgram`, at the label `trLabel`, and
the transports of single wires, at the label `transLabel`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **A good leaf**: a table coupon only at the labels of the crossings and of the transports. -/
def PlusCatalogue.GoodLeaf (s : CExpr P.R.signature) : Prop :=
  ∀ l a b, s = .table l a b → l = Cat.trLabel ∨ l = Cat.transLabel ∨ l = Cat.crossLabel

/-- Every leaf of the expression is good. -/
abbrev PlusCatalogue.Good (c : CExpr P.R.signature) : Prop := LeavesAll Cat.GoodLeaf c

variable {Cat}

namespace PlusCatalogue

@[simp] theorem good_comp (f g : CExpr P.R.signature) : Cat.Good (.comp f g) ↔ Cat.Good f ∧ Cat.Good g := Iff.rfl
@[simp] theorem good_tensor (f g : CExpr P.R.signature) : Cat.Good (.tensor f g) ↔ Cat.Good f ∧ Cat.Good g :=
  Iff.rfl
@[simp] theorem good_identity (p : ℕ × Bool) : Cat.Good (.identity p) := by
  intro l a' b' h; cases h
@[simp] theorem good_cup (p : ℕ × Bool) : Cat.Good (.cup p) := by
  intro l a' b' h; cases h
@[simp] theorem good_cap (p : ℕ × Bool) : Cat.Good (.cap p) := by
  intro l a' b' h; cases h
@[simp] theorem good_occ (k : Fin P.R.signature.coupons) : Cat.Good (.occ k) := by
  intro l a' b' h; cases h
@[simp] theorem good_select (ls : List (Fin P.R.letters)) : Cat.Good (.select ls) := by
  intro l a' b' h; cases h

@[simp] theorem good_read (a : Fin P.R.letters) : Cat.Good (.read a) := by
  intro l a' b' h; cases h
@[simp] theorem good_table (a b : ℕ × Bool) : Cat.Good (.table Cat.crossLabel a b) := by
  intro l a' b' h; cases h; exact Or.inr (Or.inr rfl)

@[simp] theorem good_transTable (a b : ℕ × Bool) : Cat.Good (.table Cat.transLabel a b) := by
  intro l a' b' h; cases h; exact Or.inr (Or.inl rfl)

variable (ws : WordProgram)

@[simp] theorem good_idPorts (ps : List (ℕ × Bool)) : Cat.Good (Cat.idPorts ws ps) := by
  induction ps with
  | nil => exact good_identity _
  | cons p ps ih => cases ps with
    | nil => exact good_identity _
    | cons q qs => exact ⟨good_identity _, ih⟩

@[simp] theorem good_cupPorts (ps : List (ℕ × Bool)) : Cat.Good (Cat.cupPorts ws ps) := by
  induction ps with
  | nil => exact good_identity _
  | cons p ps ih => cases ps with
    | nil => exact good_cup _
    | cons q qs => exact ⟨good_cup _, good_identity _, ih, good_identity _⟩

@[simp] theorem good_capPorts (ps : List (ℕ × Bool)) : Cat.Good (Cat.capPorts ws ps) := by
  induction ps with
  | nil => exact good_identity _
  | cons p ps ih => cases ps with
    | nil => exact good_cap _
    | cons q qs => exact ⟨⟨good_idPorts ws _, good_cap _, good_idPorts ws _⟩, ih⟩

@[simp] theorem good_crossP (s c : Bool) (p : ℕ × Bool) : Cat.Good (Cat.crossProgram ws s c p) := good_table _ _

@[simp] theorem good_crossPinv (s c : Bool) (p : ℕ × Bool) : Cat.Good (Cat.crossPinv ws s c p) := by
  simp [crossPinv]

@[simp] theorem good_crossLeft1 (s c : Bool) (p : ℕ × Bool) : Cat.Good (Cat.crossLeft1 ws s c p) := by
  simp [crossLeft1]

@[simp] theorem good_crossRight1 (s c : Bool) (p : ℕ × Bool) : Cat.Good (Cat.crossRight1 ws s c p) := by
  simp [crossRight1]

@[simp] theorem good_crossLeftRev (s c : Bool) (ps : List (ℕ × Bool)) : Cat.Good (Cat.crossLeftRev ws s c ps) := by
  induction ps with
  | nil => exact good_identity _
  | cons q rest ih => exact ⟨⟨good_idPorts ws _, good_crossLeft1 ws _ _ _⟩, ih, good_identity _⟩

@[simp] theorem good_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : Cat.Good (Cat.crossLeft ws s c ps) :=
  good_crossLeftRev ws s c _

@[simp] theorem good_crossRight (s c : Bool) (ps : List (ℕ × Bool)) : Cat.Good (Cat.crossRight ws s c ps) := by
  induction ps with
  | nil => exact good_identity _
  | cons p ps ih => exact ⟨⟨good_crossRight1 ws _ _ _, good_idPorts ws _⟩, good_identity _, ih⟩

theorem good_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, Cat.Good (lg o a)) :
    ∀ (offset : ℕ) (w : Word), Cat.Good (Cat.readsAt ws lg offset w)
  | _, [] => good_identity _
  | offset, a :: rest => ⟨hlg offset a, good_readsAt lg hlg (offset + 1) rest⟩

theorem good_transB (a : ℕ × Bool) (M : ℕ) : Cat.Good (Cat.transB ws a M) :=
  ⟨good_transTable _ _, good_read _, good_identity _⟩

theorem good_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), Cat.Good (Cat.transF ws D M)
  | [], _ => good_identity _
  | [a], M => good_transB ws a M
  | a :: b :: L, M => ⟨⟨good_identity _, good_transF (b :: L) M⟩, good_transB ws _ _, good_idPorts ws _⟩

theorem good_sideE (D : List (ℕ × Bool)) (ok : Bool) (wires : List Item) (tgtWires : List Item) {x : CExpr P.R.signature}
    (hx : Cat.Good x) : Cat.Good (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact good_idPorts ws _
  · split
    · split_ifs
      · exact ⟨⟨good_identity _, good_idPorts ws _, good_cup _⟩, ⟨good_identity _, good_transF ws _ _, good_identity _⟩,
          good_cap _, good_idPorts ws _, good_identity _⟩
      · exact hx
    · split_ifs
      · exact ⟨⟨good_cupPorts ws _, good_identity _, good_idPorts ws _⟩,
          ⟨good_idPorts ws _, good_transF ws _ _, good_idPorts ws _⟩, good_idPorts ws _, good_identity _,
          good_capPorts ws _⟩
      · exact hx
    · exact hx
  · exact hx

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, Cat.Good (leg i j o a))
include hleg

theorem good_occSelAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occSelAt ws leg i j k u v = some c → Cat.Good c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨good_readsAt ws _ (hleg i j) _ _, good_occ _, good_readsAt ws _ (hleg i j) _ _⟩

theorem good_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → Cat.Good c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨good_readsAt ws _ (hleg i j) _ _, good_occ _, good_readsAt ws _ (hleg i j) _ _⟩

theorem good_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k d p j = some c → Cat.Good c
  | 0, _, j, c, h => good_occSelAt ws leg hleg i j _ _ _ c h
  | d + 1, p, j, c, h => by
      simp only [readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, _, inner, hin, rfl⟩ := h
      exact ⟨⟨good_identity _, good_cup _⟩, ⟨good_crossRight ws _ _ _, good_identity _⟩, good_identity _,
        good_readoutMap i s k d _ j inner hin, good_identity _⟩

mutual
theorem good_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws leg i s t j = some c → Cat.Good c.1
  | .equality cs, j, c, h => by
      simp only [treeMap] at h
      exact good_forestMap i s cs j c h
  | .crossing _ p inv ch, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := good_treeMap i s ch j cj hcj
      exact ⟨⟨good_identity _, good_cup _⟩, ⟨good_crossRight ws _ _ _, good_identity _⟩, good_identity _, hg,
        good_identity _⟩
  | .readout _ k p d, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact good_readoutMap ws leg hleg i s k d p j e he
  | .corner _, j, c, h => by simp [treeMap] at h

theorem good_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws leg i s f j = some c → Cat.Good c.1
  | .nil, j, c, h => by simp [forestMap] at h
  | .cons t .nil, j, c, h => by
      simp only [forestMap] at h
      exact good_treeMap i s t j c h
  | .cons t (.cons t' rest), j, c, h => by
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨good_occAt ws leg hleg i j _ _ _ dup hdup, good_forestMap i s (.cons t' rest) tj.2 rj hrj,
        good_treeMap i s t (j + 1) tj htj⟩
end


variable (K : RecordKit)

theorem good_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → Cat.Good c) (i : ℕ) :
    ∀ (e : ENode) (c : CExpr P.R.signature), Cat.nodePlus ws leg K legs env i e = some c → Cat.Good c := by
  intro e c h
  cases e with
  | fixed t s g => exact good_occSelAt ws leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact good_occSelAt ws leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact good_cup _
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact good_identity _
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, _, lL, _, lJ, _, cJ, _, cR, _, cL, _, cLt, _, cRt, _, rfl⟩ := h
      exact ⟨⟨good_idPorts ws _, good_cupPorts ws _⟩,
        ⟨⟨⟨good_idPorts ws _, good_sideE ws _ _ _ _ (henv _ _ hxL)⟩, good_sideE ws _ _ _ _ (henv _ _ hxR),
          good_idPorts ws _⟩, good_idPorts ws _⟩,
        ⟨good_idPorts ws _, henv _ _ hxJ, good_idPorts ws _⟩, good_capPorts ws _, good_idPorts ws _⟩
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact ⟨henv _ _ hx, good_idPorts ws _, good_cup _, good_idPorts ws _⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact ⟨good_cupPorts ws _, ⟨good_idPorts ws _, henv _ _ hx, good_idPorts ws _⟩, good_capPorts ws _,
        good_idPorts ws _⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, dd, _, rfl⟩ := h
      exact ⟨henv _ _ hx, good_idPorts ws _, good_cap _, good_idPorts ws _⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact ⟨⟨good_cupPorts ws _, good_idPorts ws _⟩, good_idPorts ws _, henv _ _ hx⟩
  | transport p w inv =>
      simp only [nodePlus] at h
      split at h
      · split at h
        · split at h
          · cases h
            exact ⟨⟨good_cup _, good_identity _, good_identity _⟩, ⟨good_identity _, ⟨good_transTable _ _,
              good_read _, good_identity _⟩, good_identity _⟩, good_identity _, good_identity _, good_cap _⟩
          · cases h; exact ⟨good_transTable _ _, good_read _, good_identity _⟩
        · cases h
      · split at h
        · cases h
          exact ⟨⟨good_identity _, good_identity _, good_cup _⟩, ⟨good_identity _, ⟨good_transTable _ _,
            good_read _, good_identity _⟩, good_identity _⟩, good_cap _, good_identity _, good_identity _⟩
        · cases h
      · cases h
  | detached t w =>
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, _, rfl⟩ := h
        exact ⟨good_occAt ws leg hleg i 0 _ _ _ incl hincl,
          ⟨good_identity _, ⟨good_occAt ws leg hleg i 1 _ _ _ one hone, good_treeMap ws leg hleg i _ t 2 tm htm⟩,
            good_identity _⟩, ⟨good_identity _, good_crossLeft ws _ _ _⟩, good_occAt ws leg hleg i _ _ _ _ two htwo,
          good_idPorts ws _⟩
      · cases h

theorem good_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ c ∈ acc, ∀ x, c = some x → Cat.Good x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → Cat.Good x
  | _, acc, [], hacc => hacc
  | i, acc, e :: rest, hacc => by
      simp only [plusFrom]
      refine good_plusFrom legs (i + 1) _ rest ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine good_nodePlus ws leg hleg K legs _ ?_ i e x hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

end PlusCatalogue

/-- **Every leaf of the expansion is no layer of readers, and every table at a leaf is a crossing**, for legs whose
leaves are of this kind. -/
theorem Record.plusWithG_good (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, Cat.Good (leg i j o a)) (K : RecordKit) (r : Record) :
    Cat.Good (Record.plusWithG Cat leg K r).2 := by
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact PlusCatalogue.good_identity _
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.good_plusFrom r.program leg hleg K (r.exprLegs K) 0 [] r.exprs
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **The leaves of the expansion with readers at the starts of the runs**: every table a transport or a crossing. -/
theorem Record.plusWith_leaves (Cat : PlusCatalogue P) (hlab : Cat.transLabel = Cat.trLabel)
    (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit) (r : Record) :
    LeavesAll (fun s => ∀ l a b, s = .table l a b → l = Cat.trLabel ∨ l = Cat.crossLabel)
      (Record.plusWith Cat starts K r).2 := by
  have h := Record.plusWithG_good Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) (fun i j o a => by
    unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg; split
    · exact PlusCatalogue.good_select _
    · split
      · exact PlusCatalogue.good_read _
      · exact PlusCatalogue.good_identity _) K r
  exact LeavesAll.mono (fun _ hs l a b e => by
    rcases hs l a b e with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inl (h'.trans hlab)
    · exact Or.inr h') h

end SymPlGH.Paper.Section14Record
