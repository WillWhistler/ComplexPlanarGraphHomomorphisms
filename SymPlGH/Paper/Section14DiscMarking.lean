module

public import SymPlGH.Paper.Section14DiscLinkedBalance
public import SymPlGH.Paper.Section14DiscBits
public import SymPlGH.Paper.Section14DiscBitsRoot
public import SymPlGH.Paper.Section14DiscBitsBasic

/-!
# The bit of a turn letter marks the wires through the parts without blocks (Section 14.10, Lemma 14.55)

The bit of a turn letter (`Bit`: linked to it by a chain of letters, off the colour wires) read at the letters of the
two sides of an expression of identities, cups, caps and crossings of colour letters sitting in `D` is a marking of
the wires through it (`marking_bitRel`, `BitRel`), active when the bit holds at a letter of one of its leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-- **The bits of a list of letters** under a predicate. -/
def markBits (M : ℕ × ℕ → Prop) (L : List ((ℕ × ℕ) × Bool)) : List Bool := L.map fun p => decide (M p.1)

theorem getElem?_markBits (M : ℕ × ℕ → Prop) (L : List ((ℕ × ℕ) × Bool)) (k : ℕ) :
    (markBits M L)[k]? = (L[k]?).map fun p => decide (M p.1) := by
  simp [markBits]

theorem markBits_append (M : ℕ × ℕ → Prop) (L L' : List ((ℕ × ℕ) × Bool)) :
    markBits M (L ++ L') = markBits M L ++ markBits M L' := by
  simp [markBits]

theorem any_markBits_of_mem {M : ℕ × ℕ → Prop} {L : List ((ℕ × ℕ) × Bool)} {y : ℕ × ℕ}
    (hy : y ∈ L.map Prod.fst) (hM : M y) : (markBits M L).any id = true := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  exact List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨p, hp, by simp [hM]⟩, rfl⟩

theorem markBits_lettersAt (M : ℕ × ℕ → Prop) (o m : ℕ) (b b' : Bool) :
    markBits M (lettersAt o m b) = markBits M (lettersAt o m b') := by
  simp [markBits, lettersAt]

section Marking

variable {P : PlusData} {Cat : PlusCatalogue P} {wsr : WordProgram}

/-- **A letter of a leaf of an expression read from the leaf `o` satisfies `M`.** -/
def MarkedLeaf (W : WordProgram) (M : ℕ × ℕ → Prop) (c : CExpr P.R.signature) (o : ℕ) : Prop :=
  ∃ e ∈ leavesFrom c o, ∃ y, (y ∈ (runSrc W e.2 e.1).map Prod.fst ∨ y ∈ (runTgt W e.2 e.1).map Prod.fst) ∧ M y

/-- The colour letter of a crossing of a colour letter is on a colour wire. -/
theorem colourTurnC_colCross (hinj : Cat.LettersApart) {D : CExpr P.R.signature} {o l : ℕ} {s t : ℕ × Bool}
    (hm : (o, CExpr.table l s t) ∈ leavesFrom D 0) (hx : ColCross Cat wsr s t) :
    ColourTurnC Cat wsr D (o, (portWordAt (Cat.plusProgram wsr) s).length) := by
  obtain ⟨Y, A, hs, ht, ⟨sc, cc, rfl⟩, -⟩ := hx.words
  unfold ColourTurnC
  rw [colAt_of_mem (leavesFrom_nodup D 0) hm]
  have hl : leafLetterF Cat wsr (CExpr.table l s t) (portWordAt (Cat.plusProgram wsr) s).length =
      some (P.X.letterOf (Cat.colourLetter sc cc)) := by
    simp [leafLetterF, ht]
  rw [hl]
  simp only [Option.map_some, Option.getD_some, colF, decide_eq_true_eq]
  rw [colourW_letter hinj (Cat.colourLetter_mem sc cc), isColour_colourLetter']
  rfl

/-- **The bit of a turn letter marks the wires through an expression without blocks** sitting at the leaf `o` of `D`
(Lemma 14.55, Stage A to B): the bits of the letters of its two sides satisfy `BitRel`, active when the bit holds at a
letter of one of its leaves. -/
theorem marking_bitRel (hinj : Cat.LettersApart) (x₀ : ℕ × ℕ) {D : CExpr P.R.signature}
    (hcol : ∀ x y φ, RunJoins (Cat.plusProgram wsr) D 0 x y φ →
      (ColourTurnC Cat wsr D x ↔ ColourTurnC Cat wsr D y))
    (hX : ColTables Cat wsr D) :
    ∀ {c : CExpr P.R.signature}, BlocksOf (fun _ => False) c → ∀ (o : ℕ) {U V : List (Fin P.R.letters)},
      SitsAt Cat wsr D c o → CExpr.Typed P.X (Cat.plusProgram wsr) c U V →
      ∃ act, BitRel (Cat.plusProgram wsr) c (markBits (Bit Cat wsr D x₀) (runSrc (Cat.plusProgram wsr) c o))
        (markBits (Bit Cat wsr D x₀) (runTgt (Cat.plusProgram wsr) c o)) act ∧
        (MarkedLeaf (Cat.plusProgram wsr) (Bit Cat wsr D x₀) c o → act = true) := by
  intro c hc
  induction hc with
  | identity p =>
      intro o U V _ _
      refine ⟨_, ⟨rfl, by simp [markBits, runSrc, lettersAt], rfl⟩, fun ⟨e, he, y, hy, hM⟩ => ?_⟩
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only [Bool.or_eq_true_iff]
      rcases hy with hy | hy
      · exact Or.inl (any_markBits_of_mem hy hM)
      · exact Or.inr (any_markBits_of_mem hy hM)
  | cup p =>
      intro o U V _ _
      refine ⟨_, ⟨rfl, ⟨markBits (Bit Cat wsr D x₀) (lettersAt o (portWordAt (Cat.plusProgram wsr) p).length false),
        by simp [markBits, lettersAt], ?_⟩, rfl⟩, fun ⟨e, he, y, hy, hM⟩ => ?_⟩
      · simp only [runTgt, markBits_append]
        rw [markBits, markBits, List.map_reverse]
        congr 1
        exact congrArg List.reverse (markBits_lettersAt _ _ _ _ _)
      · simp only [leavesFrom, List.mem_singleton] at he
        subst he
        simp only [Bool.or_eq_true_iff]
        rcases hy with hy | hy
        · simp [runSrc] at hy
        · exact Or.inr (any_markBits_of_mem hy hM)
  | cap p =>
      intro o U V _ _
      refine ⟨_, ⟨rfl, ⟨markBits (Bit Cat wsr D x₀) (lettersAt o (portWordAt (Cat.plusProgram wsr) p).length false),
        by simp [markBits, lettersAt], ?_⟩, rfl⟩, fun ⟨e, he, y, hy, hM⟩ => ?_⟩
      · simp only [runSrc, markBits_append]
        rw [markBits, markBits, List.map_reverse]
        congr 1
        exact congrArg List.reverse (markBits_lettersAt _ _ _ _ _)
      · simp only [leavesFrom, List.mem_singleton] at he
        subst he
        simp only [Bool.or_eq_true_iff]
        rcases hy with hy | hy
        · exact Or.inl (any_markBits_of_mem hy hM)
        · simp [runTgt] at hy
  | table l s t =>
      intro o U V hs _
      have hm : (o, CExpr.table l s t) ∈ leavesFrom D 0 := hs.2.1 _ (by simp [leavesFrom])
      have hx := hX o l s t hm
      have hj := bit_colCross (x₀ := x₀) hinj hcol hm hx
      obtain ⟨Y, A, hsw, htw, -, hcont⟩ := hx.words
      have hsl : (portWordAt (Cat.plusProgram wsr) s).length = Y.length + 1 := by simp [hsw]
      have htl : (portWordAt (Cat.plusProgram wsr) t).length = Y.length + 1 := by simp [htw]
      have hc0 := colourTurnC_colCross hinj hm hx
      -- the continuation stays in the source
      have hlt : ∀ j, tableCont (Cat.plusProgram wsr) s (portWordAt (Cat.plusProgram wsr) s).length j <
          (portWordAt (Cat.plusProgram wsr) s).length := fun j => by
        rw [hsl, hcont]; exact Nat.mod_lt _ (Nat.succ_pos _)
      -- the bits of the joined letters agree
      have hjoin : ∀ j < (portWordAt (Cat.plusProgram wsr) t).length,
          (Bit Cat wsr D x₀ (o, (portWordAt (Cat.plusProgram wsr) s).length + j) ↔
            Bit Cat wsr D x₀ (o, tableCont (Cat.plusProgram wsr) s (portWordAt (Cat.plusProgram wsr) s).length j)) :=
        fun j hjt => hj _ _ false ⟨j, hjt, rfl, rfl, rfl⟩
      have hsrc : ∀ k, (markBits (Bit Cat wsr D x₀) (runSrc (Cat.plusProgram wsr) (CExpr.table (S := P.R.signature) l s t) o))[k]? =
          if k < (portWordAt (Cat.plusProgram wsr) s).length then some (decide (Bit Cat wsr D x₀ (o, k))) else none := by
        intro k
        rw [getElem?_markBits]
        simp only [runSrc, lettersAt, List.getElem?_map]
        split_ifs with hk
        · rw [List.getElem?_range hk]; rfl
        · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]; rfl
      have htgt : ∀ k, (markBits (Bit Cat wsr D x₀) (runTgt (Cat.plusProgram wsr) (CExpr.table (S := P.R.signature) l s t) o))[k]? =
          if k < (portWordAt (Cat.plusProgram wsr) t).length then
            some (decide (Bit Cat wsr D x₀ (o, (portWordAt (Cat.plusProgram wsr) s).length + k))) else none := by
        intro k
        rw [getElem?_markBits]
        simp only [runTgt, List.getElem?_map]
        split_ifs with hk
        · rw [List.getElem?_range hk]; rfl
        · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]; rfl
      refine ⟨_, ⟨⟨by simp [markBits, runSrc, lettersAt], by simp [markBits, runTgt], fun hmk => ?_, fun j hjt => ?_⟩, rfl⟩,
        fun ⟨e, he, y, hy, hM⟩ => ?_⟩
      · exfalso
        have : s.2 = false := hX o l s t hm |>.1
        simp [IsMarker, this] at hmk
      · rw [htgt, hsrc]
        simp only [hjt, hlt j, ↓reduceIte]
        constructor
        · intro _
          simp only [Option.some.injEq, decide_eq_decide]
          exact hjoin j hjt
        · intro hnp
          -- an unpassed letter is the colour letter
          have hj0 : j = 0 := by
            by_contra hne
            refine hnp ⟨Nat.pos_of_ne_zero hne, ?_⟩
            rw [hsl, hcont, show j + Y.length = (j - 1) + (Y.length + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          subst hj0
          have hb : ¬ Bit Cat wsr D x₀ (o, (portWordAt (Cat.plusProgram wsr) s).length) := fun h => h.2 hc0
          refine ⟨by simp only [Nat.add_zero]; simp [hb], fun _ => ?_⟩
          have hb' := mt (hjoin 0 hjt).mpr (by simpa using hb)
          simp [hb']
      · simp only [leavesFrom, List.mem_singleton] at he
        subst he
        simp only [Bool.or_eq_true_iff]
        rcases hy with hy | hy
        · exact Or.inl (any_markBits_of_mem hy hM)
        · exact Or.inr (any_markBits_of_mem hy hM)
  | block hB => exact hB.elim
  | comp hf hg ihf ihg =>
      rename_i f g
      intro o U V hs ht
      obtain ⟨Mw, tf, tg⟩ := typed_comp_inv ht
      obtain ⟨a₁, r₁, w₁⟩ := ihf o hs.comp_left tf
      obtain ⟨a₂, r₂, w₂⟩ := ihg (o + leafCount f) hs.comp_right tg
      have l1 := (typed_lengths f o tf).2
      have l2 := (typed_lengths g (o + leafCount f) tg).1
      have hmid : markBits (Bit Cat wsr D x₀) (runTgt (Cat.plusProgram wsr) f o) =
          markBits (Bit Cat wsr D x₀) (runSrc (Cat.plusProgram wsr) g (o + leafCount f)) := by
        apply List.ext_getElem (by simp [markBits, l1, l2])
        intro k h₁ h₂
        simp only [markBits, List.getElem_map, decide_eq_decide]
        exact bandsConst_comp (bit_bandsConst x₀ hcol) hs k (by simpa [markBits] using h₁) (by simpa [markBits] using h₂)
      rw [← hmid] at r₂
      refine ⟨a₁ || a₂, ⟨_, a₁, a₂, r₁, r₂, rfl⟩, fun ⟨e, he, y, hy, hM⟩ => ?_⟩
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · simp [w₁ ⟨e, he, y, hy, hM⟩]
      · simp [w₂ ⟨e, he, y, hy, hM⟩]
  | tensor hf hg ihf ihg =>
      rename_i f g
      intro o U V hs ht
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, tf, tg⟩ := typed_tensor_inv ht
      obtain ⟨a₁, r₁, w₁⟩ := ihf o hs.tensor_left tf
      obtain ⟨a₂, r₂, w₂⟩ := ihg (o + leafCount f) hs.tensor_right tg
      refine ⟨a₁ || a₂, ⟨_, _, _, _, a₁, a₂, by simp only [runSrc, markBits_append],
        by simp only [runTgt, markBits_append], r₁, r₂, rfl⟩, fun ⟨e, he, y, hy, hM⟩ => ?_⟩
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · simp [w₁ ⟨e, he, y, hy, hM⟩]
      · simp [w₂ ⟨e, he, y, hy, hM⟩]

end Marking

section Terms

variable {P : PlusData} {Cat : PlusCatalogue P} {wsr : WordProgram}

/-- **The identities of a composite of parts are on listed strings.** -/
def IdentsOn (Cat : PlusCatalogue P) : Term Letter (Piece P) → Prop
  | .atom _ => True
  | .ident w => Cat.Listed w
  | .comp f g => IdentsOn Cat f ∧ IdentsOn Cat g
  | .tensor f g => IdentsOn Cat f ∧ IdentsOn Cat g

theorem blocksOf_idPorts_free (ws : WordProgram) : ∀ ps : List (ℕ × Bool),
    BlocksOf (fun _ => False) (Cat.idPorts ws ps)
  | [] => .identity _
  | [_] => .identity _
  | _ :: _ :: ps => .tensor (.identity _) (blocksOf_idPorts_free ws (_ :: ps))

theorem markBits_replicate_of {M : ℕ × ℕ → Prop} {L : List ((ℕ × ℕ) × Bool)} {n : ℕ} (hl : L.length = n)
    (h : ∀ y ∈ L, ¬ M y.1) : markBits M L = List.replicate n false := by
  subst hl
  apply List.ext_getElem (by simp [markBits])
  intro k h₁ h₂
  simp only [markBits, List.getElem_map, List.getElem_replicate, decide_eq_false_iff_not]
  exact h _ (List.getElem_mem _)

/-- **The bit of a turn letter marks the wires through a composite of parts** (Lemma 14.55, Stage A to B), its local
tensors unmarked at their sides: the bits of the letters of the two sides of the composite satisfy `termBits`, active
when the bit holds at a letter of a leaf of a part that is no local tensor. -/
theorem termBits_of_marking (hinj : Cat.LettersApart) (x₀ : ℕ × ℕ) {D : CExpr P.R.signature}
    (hcol : ∀ x y φ, RunJoins (Cat.plusProgram wsr) D 0 x y φ →
      (ColourTurnC Cat wsr D x ↔ ColourTurnC Cat wsr D y))
    (hX : ColTables Cat wsr D) :
    ∀ (t : Term Letter (Piece P)) (o : ℕ) {U V : List (Fin P.R.letters)},
      SitsAt Cat wsr D (flatten Cat wsr t) o → CExpr.Typed P.X (Cat.plusProgram wsr) (flatten Cat wsr t) U V →
      IdentsOn Cat t →
      (∀ p ∈ atomsAt Cat wsr t o,
        (p.1.kind = .local →
          (runSrc (Cat.plusProgram wsr) p.1.expr p.2).length = p.1.src.length ∧
          (runTgt (Cat.plusProgram wsr) p.1.expr p.2).length = p.1.tgt.length ∧
          (∀ y ∈ runSrc (Cat.plusProgram wsr) p.1.expr p.2, ¬ Bit Cat wsr D x₀ y.1) ∧
          ∀ y ∈ runTgt (Cat.plusProgram wsr) p.1.expr p.2, ¬ Bit Cat wsr D x₀ y.1) ∧
        (p.1.kind ≠ .local → BlocksOf (fun _ => False) p.1.expr)) →
      ∃ act, termBits Cat wsr t (markBits (Bit Cat wsr D x₀) (runSrc (Cat.plusProgram wsr) (flatten Cat wsr t) o))
          (markBits (Bit Cat wsr D x₀) (runTgt (Cat.plusProgram wsr) (flatten Cat wsr t) o)) act ∧
        ((∃ p ∈ atomsAt Cat wsr t o, p.1.kind ≠ .local ∧
          MarkedLeaf (Cat.plusProgram wsr) (Bit Cat wsr D x₀) p.1.expr p.2) → act = true)
  | .atom a, o, U, V, hs, ht, _, ha => by
      obtain ⟨hloc, hnl⟩ := ha (a, o) (by simp [atomsAt])
      by_cases hk : a.kind = .local
      · obtain ⟨l1, l2, z1, z2⟩ := hloc hk
        refine ⟨false, ?_, fun ⟨p, hp, hpk, _⟩ => ?_⟩
        · simp only [termBits, hk, ↓reduceIte]
          exact ⟨markBits_replicate_of l1 z1, markBits_replicate_of l2 z2, trivial⟩
        · simp only [atomsAt, List.mem_singleton] at hp
          subst hp
          exact absurd hk hpk
      · obtain ⟨act, hr, hw⟩ := marking_bitRel hinj x₀ hcol hX (hnl hk) o hs ht
        refine ⟨act, (termBits_atom_of hk).mpr hr, fun ⟨p, hp, _, hm⟩ => ?_⟩
        simp only [atomsAt, List.mem_singleton] at hp
        subst hp
        exact hw hm
  | .ident w, o, U, V, hs, ht, hid, _ => by
      have hs' : SitsAt Cat wsr D (Cat.idPorts wsr (leafPorts Cat wsr w)) o := hs
      have ht' : CExpr.Typed P.X (Cat.plusProgram wsr) (Cat.idPorts wsr (leafPorts Cat wsr w)) U V := ht
      obtain ⟨act, hr, -⟩ := marking_bitRel hinj x₀ hcol hX (blocksOf_idPorts_free wsr (leafPorts Cat wsr w)) o hs' ht'
      obtain ⟨he, hl, hact⟩ := bitRel_idPorts Cat wsr (portWordAt_emptyAddr (Cat := Cat) (ws := wsr)) _ _ _ _ hr
      have hpw := pws_leafPorts (Cat := Cat) (ws := wsr) w hid
      simp only [PlusCatalogue.pws] at hpw
      rw [hpw] at hl
      refine ⟨act, ⟨he, hl, ?_⟩, fun ⟨p, hp, _⟩ => by simp [atomsAt] at hp⟩
      change act = ((markBits (Bit Cat wsr D x₀) (runSrc (Cat.plusProgram wsr) (Cat.idPorts wsr (leafPorts Cat wsr w)) o)).any id ||
        (markBits (Bit Cat wsr D x₀) (runTgt (Cat.plusProgram wsr) (Cat.idPorts wsr (leafPorts Cat wsr w)) o)).any id)
      rw [he, Bool.or_self]
      exact hact
  | .comp f g, o, U, V, hs, ht, hid, ha => by
      obtain ⟨Mw, tf, tg⟩ := typed_comp_inv ht
      obtain ⟨a₁, r₁, w₁⟩ := termBits_of_marking hinj x₀ hcol hX f o hs.comp_left tf hid.1
        (fun p hp => ha p (by simp [atomsAt, hp]))
      obtain ⟨a₂, r₂, w₂⟩ := termBits_of_marking hinj x₀ hcol hX g _ hs.comp_right tg hid.2
        (fun p hp => ha p (by simp [atomsAt, hp]))
      have l1 := (typed_lengths (flatten Cat wsr f) o tf).2
      have l2 := (typed_lengths (flatten Cat wsr g) (o + leafCount (flatten Cat wsr f)) tg).1
      have hmid : markBits (Bit Cat wsr D x₀) (runTgt (Cat.plusProgram wsr) (flatten Cat wsr f) o) =
          markBits (Bit Cat wsr D x₀) (runSrc (Cat.plusProgram wsr) (flatten Cat wsr g) (o + leafCount (flatten Cat wsr f))) := by
        apply List.ext_getElem (by simp [markBits, l1, l2])
        intro k h₁ h₂
        simp only [markBits, List.getElem_map, decide_eq_decide]
        exact bandsConst_comp (bit_bandsConst x₀ hcol) hs k (by simpa [markBits] using h₁) (by simpa [markBits] using h₂)
      rw [← hmid] at r₂
      refine ⟨a₁ || a₂, ⟨_, a₁, a₂, r₁, r₂, rfl⟩, fun ⟨p, hp, hk, hm⟩ => ?_⟩
      simp only [atomsAt, List.mem_append] at hp
      rcases hp with hp | hp
      · simp [w₁ ⟨p, hp, hk, hm⟩]
      · simp [w₂ ⟨p, hp, hk, hm⟩]
  | .tensor f g, o, U, V, hs, ht, hid, ha => by
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, tf, tg⟩ := typed_tensor_inv ht
      obtain ⟨a₁, r₁, w₁⟩ := termBits_of_marking hinj x₀ hcol hX f o hs.tensor_left tf hid.1
        (fun p hp => ha p (by simp [atomsAt, hp]))
      obtain ⟨a₂, r₂, w₂⟩ := termBits_of_marking hinj x₀ hcol hX g _ hs.tensor_right tg hid.2
        (fun p hp => ha p (by simp [atomsAt, hp]))
      refine ⟨a₁ || a₂, ⟨_, _, _, _, a₁, a₂, by simp only [flatten, runSrc, markBits_append],
        by simp only [flatten, runTgt, markBits_append], r₁, r₂, rfl⟩, fun ⟨p, hp, hk, hm⟩ => ?_⟩
      simp only [atomsAt, List.mem_append] at hp
      rcases hp with hp | hp
      · simp [w₁ ⟨p, hp, hk, hm⟩]
      · simp [w₂ ⟨p, hp, hk, hm⟩]

end Terms

end SymPlGH.Paper.Section14Composite
