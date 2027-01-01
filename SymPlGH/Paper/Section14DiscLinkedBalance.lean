module

public import SymPlGH.Paper.Section14DiscLinkedDefs
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit

/-!
# The balance of a component of letters along the disc of the root (Section 14.10, Lemma 14.55)

Chains of letters (`StepLinked`) are lists of steps with their directions (`stepLinked_letterChain`). A typed
expression reads at its two sides as many letters as its words have (`typed_lengths`). The **imbalance** of an
expression for a set `C` of letters and a weight `wt` of the letters of the datum is the weight of the letters in `C`
read at its target less that read at its source (`imb`). It adds up over juxtapositions, and over composites whose
middle letters lie in `C` together at the two ends of each band (`imb_comp`, `imb_tensor`). Identities, cups and caps
have imbalance zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

/-! ## Chains of letters -/

section Chains

variable {P : PlusData} (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (c : CExpr P.R.signature)

/-- The chain read backwards: its steps in the reverse order, each in the other direction. -/
def chainRev (s : List (FlowStep × Bool)) : List (FlowStep × Bool) := (s.map fun p => (p.1, !p.2)).reverse

theorem letterChain_append : ∀ (x : ℕ × ℕ) (s : List (FlowStep × Bool)) (y z : ℕ × ℕ) (s' : List (FlowStep × Bool)),
    LetterChainOK ws passes c x s y → LetterChainOK ws passes c y s' z → LetterChainOK ws passes c x (s ++ s') z
  | x, [], y, z, s', h, h' => by
      simp only [LetterChainOK] at h
      subst h
      simpa using h'
  | x, (st, true) :: s, y, z, s', h, h' => by
      obtain ⟨w, hw, hc⟩ := h
      exact ⟨w, hw, letterChain_append w s y z s' hc h'⟩
  | x, (st, false) :: s, y, z, s', h, h' => by
      obtain ⟨w, hw, hc⟩ := h
      exact ⟨w, hw, letterChain_append w s y z s' hc h'⟩

theorem letterChain_rev : ∀ (x : ℕ × ℕ) (s : List (FlowStep × Bool)) (y : ℕ × ℕ),
    LetterChainOK ws passes c x s y → LetterChainOK ws passes c y (chainRev s) x
  | x, [], y, h => by
      simp only [LetterChainOK] at h
      subst h
      simp [chainRev, LetterChainOK]
  | x, (st, true) :: s, y, h => by
      obtain ⟨w, hw, hc⟩ := h
      have ih := letterChain_rev w s y hc
      simp only [chainRev, List.map_cons, List.reverse_cons, Bool.not_true] at ih ⊢
      exact letterChain_append ws passes c y _ w x _ ih ⟨x, hw, rfl⟩
  | x, (st, false) :: s, y, h => by
      obtain ⟨w, hw, hc⟩ := h
      have ih := letterChain_rev w s y hc
      simp only [chainRev, List.map_cons, List.reverse_cons, Bool.not_false] at ih ⊢
      exact letterChain_append ws passes c y _ w x _ ih ⟨x, hw, rfl⟩

/-- **Two letters linked by a chain of letters are joined by a list of steps with their directions.** -/
theorem stepLinked_letterChain {x₀ x₁ : ℕ × ℕ}
    (h : Relation.EqvGen (fun x y => ∃ st, StepJoins ws passes c st x y) x₀ x₁) :
    ∃ s, LetterChainOK ws passes c x₀ s x₁ := by
  induction h with
  | rel x y hxy =>
      obtain ⟨st, h⟩ := hxy
      exact ⟨[(st, true)], y, h, rfl⟩
  | refl x => exact ⟨[], rfl⟩
  | symm x y _ ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨chainRev s, letterChain_rev ws passes c x s y hs⟩
  | trans x y z _ _ ih1 ih2 =>
      obtain ⟨s, hs⟩ := ih1
      obtain ⟨s', hs'⟩ := ih2
      exact ⟨s ++ s', letterChain_append ws passes c x s y z s' hs hs'⟩

/-- A list of steps joins two letters linked by a chain. -/
theorem letterChain_stepLinked : ∀ {x₀ : ℕ × ℕ} {s : List (FlowStep × Bool)} {x₁ : ℕ × ℕ},
    LetterChainOK ws passes c x₀ s x₁ →
      Relation.EqvGen (fun x y => ∃ st, StepJoins ws passes c st x y) x₀ x₁
  | x₀, [], x₁, h => by
      simp only [LetterChainOK] at h
      subst h
      exact .refl _
  | x₀, (st, true) :: s, x₁, h => by
      obtain ⟨w, hw, hc⟩ := h
      exact .trans _ _ _ (.rel _ _ ⟨st, hw⟩) (letterChain_stepLinked hc)
  | x₀, (st, false) :: s, x₁, h => by
      obtain ⟨w, hw, hc⟩ := h
      exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨st, hw⟩)) (letterChain_stepLinked hc)

end Chains

theorem stepLinked_iff_letterChain {P : PlusData} (ws : WordProgram) (c : CExpr P.R.signature) (x₀ x₁ : ℕ × ℕ) :
    StepLinked ws c x₀ x₁ ↔ ∃ s, LetterChainOK ws (plusPasses ws) c x₀ s x₁ :=
  ⟨fun h => stepLinked_letterChain ws (plusPasses ws) c h,
    fun ⟨_, h⟩ => letterChain_stepLinked ws (plusPasses ws) c h⟩

/-! ## The lengths of the sides of a typed expression -/

section Lengths

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} {X : CompressedExpansion S}
  {ws : WordProgram}

theorem typed_occ_inv' {k : Fin S.coupons} {u v : List (Fin n)} (h : CExpr.Typed X ws (.occ k) u v) :
    u = S.input k ∧ v = S.output k := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

/-- **A typed expression reads as many letters at its sides as its words have.** -/
theorem typed_lengths : ∀ (c : CExpr S) {U V : List (Fin n)} (o : ℕ), CExpr.Typed X ws c U V →
    (runSrc ws c o).length = U.length ∧ (runTgt ws c o).length = V.length
  | .occ k, U, V, o, h => by
      obtain ⟨rfl, rfl⟩ := typed_occ_inv' h
      simp [runSrc, runTgt, lettersAt]
  | .read a, U, V, o, h => by
      obtain ⟨rfl, rfl⟩ := typed_read_inv h
      simp [runSrc, runTgt, lettersAt]
  | .select ls, U, V, o, h => by
      obtain ⟨rfl, rfl⟩ := typed_select_inv h
      simp [runSrc, runTgt, lettersAt]
  | .table l s t, U, V, o, h => by
      obtain ⟨rfl, rfl⟩ := typed_table_inv h
      simp [runSrc, runTgt, lettersAt]
  | .identity p, U, V, o, h => by
      obtain ⟨rfl, rfl⟩ := typed_identity_inv h
      simp [runSrc, runTgt, lettersAt, portW]
  | .cup p, U, V, o, h => by
      obtain ⟨rfl, rfl⟩ := typed_cup_inv h
      simp [runSrc, runTgt, lettersAt, WordNode.dualWord]
  | .cap p, U, V, o, h => by
      obtain ⟨rfl, rfl⟩ := typed_cap_inv h
      simp [runSrc, runTgt, lettersAt, WordNode.dualWord]
  | .comp f g, U, V, o, h => by
      obtain ⟨M, hf, hg⟩ := typed_comp_inv h
      exact ⟨(typed_lengths f o hf).1, (typed_lengths g (o + leafCount f) hg).2⟩
  | .tensor f g, U, V, o, h => by
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, hf, hg⟩ := typed_tensor_inv h
      have a := typed_lengths f o hf
      have b := typed_lengths g (o + leafCount f) hg
      simp [runSrc, runTgt, a.1, a.2, b.1, b.2]

end Lengths

/-! ## The imbalance of an expression -/

section Imbalance

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} {X : CompressedExpansion S}
  {ws : WordProgram} (C : ℕ × ℕ → Prop) (wt : Fin n → ℤ)

/-- **The imbalance of an expression** whose first leaf is `o`, typed from `U` to `V`: the weight of the letters in
`C` read at its target less that read at its source. -/
def imb (ws : WordProgram) (c : CExpr S) (o : ℕ) (U V : List (Fin n)) : ℤ :=
  slotSum C wt (runTgt ws c o) V - slotSum C wt (runSrc ws c o) U

variable {C wt}

theorem imb_tensor {f g : CExpr S} {o : ℕ} {U₁ U₂ V₁ V₂ : List (Fin n)} (hf : CExpr.Typed X ws f U₁ V₁) :
    imb C wt ws (.tensor f g) o (U₁ ++ U₂) (V₁ ++ V₂) =
      imb C wt ws f o U₁ V₁ + imb C wt ws g (o + leafCount f) U₂ V₂ := by
  have a := typed_lengths f o hf
  simp only [imb, runSrc, runTgt]
  rw [slotSum_append a.1, slotSum_append a.2]
  ring

/-- **A composite adds the imbalances of its arms** when the letters at the two ends of each place of its band lie in
`C` together. -/
theorem imb_comp {f g : CExpr S} {o : ℕ} {U M V : List (Fin n)} (hf : CExpr.Typed X ws f U M)
    (hg : CExpr.Typed X ws g M V)
    (hC : ∀ k (h₁ : k < (runTgt ws f o).length) (h₂ : k < (runSrc ws g (o + leafCount f)).length),
      (C (runTgt ws f o)[k].1 ↔ C (runSrc ws g (o + leafCount f))[k].1)) :
    imb C wt ws (.comp f g) o U V = imb C wt ws f o U M + imb C wt ws g (o + leafCount f) M V := by
  have a := typed_lengths f o hf
  have b := typed_lengths g (o + leafCount f) hg
  have hm : slotSum C wt (runTgt ws f o) M = slotSum C wt (runSrc ws g (o + leafCount f)) M :=
    slotSum_congr M (by rw [a.2, b.1]) hC
  simp only [imb, runSrc, runTgt]
  rw [hm]
  ring

theorem imb_identity (p : ℕ × Bool) (o : ℕ) (U V : List (Fin n)) (h : CExpr.Typed X ws (.identity (S := S) p) U V) :
    imb C wt ws (.identity (S := S) p) o U V = 0 := by
  obtain ⟨rfl, rfl⟩ := typed_identity_inv h
  simp [imb, runSrc, runTgt]

theorem imb_read (a : Fin n) (o : ℕ) (U V : List (Fin n)) (h : CExpr.Typed X ws (.read (S := S) a) U V)
    (h01 : C (o, 1) ↔ C (o, 0)) : imb C wt ws (.read (S := S) a) o U V = 0 := by
  obtain ⟨rfl, rfl⟩ := typed_read_inv h
  by_cases h1 : C (o, 0) <;> simp [imb, runSrc, runTgt, lettersAt, slotSum, h01, h1]

end Imbalance

/-! ## The imbalance of the identities -/

section Idents

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {C : ℕ × ℕ → Prop} {wt : Fin P.R.letters → ℤ}

theorem imb_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ) {U V : List (Fin P.R.letters)},
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.idPorts ws ps) U V →
    imb C wt (Cat.plusProgram ws) (Cat.idPorts ws ps) o U V = 0
  | [], o, U, V, h => imb_identity _ o U V h
  | [p], o, U, V, h => imb_identity p o U V h
  | p :: q :: ps, o, U, V, h => by
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, h1, h2⟩ := typed_tensor_inv h
      simp only [PlusCatalogue.idPorts]
      rw [imb_tensor h1, imb_identity p o U₁ V₁ h1, imb_idPorts (q :: ps) _ h2]
      ring

end Idents

/-! ## The atoms of a composite of parts, and its balance -/

section Terms

variable {P : PlusData} (Cat : PlusCatalogue P) (wsr : WordProgram)

/-- **The parts of a composite with their first leaves** in its flattened expression from the leaf `o`. -/
def atomsAt : Term Letter (Piece P) → ℕ → List (Piece P × ℕ)
  | .atom a, o => [(a, o)]
  | .ident _, _ => []
  | .comp f g, o => atomsAt f o ++ atomsAt g (o + leafCount (flatten Cat wsr f))
  | .tensor f g, o => atomsAt f o ++ atomsAt g (o + leafCount (flatten Cat wsr f))

/-- **An expression sits at the leaf `o` of an expression `D`**: its bands are bands of `D`, its leaves are leaves of
`D`, and its joins are joins of `D`. -/
def SitsAt (D c : CExpr P.R.signature) (o : ℕ) : Prop :=
  (∀ p ∈ compPairs (Cat.plusProgram wsr) c o, p ∈ compPairs (Cat.plusProgram wsr) D 0) ∧
    (∀ e ∈ leavesFrom c o, e ∈ leavesFrom D 0) ∧
    ∀ x y φ, RunJoins (Cat.plusProgram wsr) c o x y φ → RunJoins (Cat.plusProgram wsr) D 0 x y φ

variable {Cat wsr}

theorem subAt_self (D : CExpr P.R.signature) : SitsAt Cat wsr D D 0 :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ _ h => h⟩

theorem SitsAt.comp_left {D f g : CExpr P.R.signature} {o : ℕ} (h : SitsAt Cat wsr D (.comp f g) o) :
    SitsAt Cat wsr D f o :=
  ⟨fun p hp => h.1 p (by simp [compPairs, hp]), fun e he => h.2.1 e (by simp [leavesFrom, he]),
    fun x y φ hj => h.2.2 x y φ (Or.inl hj)⟩

theorem SitsAt.comp_right {D f g : CExpr P.R.signature} {o : ℕ} (h : SitsAt Cat wsr D (.comp f g) o) :
    SitsAt Cat wsr D g (o + leafCount f) :=
  ⟨fun p hp => h.1 p (by simp [compPairs, hp]), fun e he => h.2.1 e (by simp [leavesFrom, he]),
    fun x y φ hj => h.2.2 x y φ (Or.inr (Or.inl hj))⟩

theorem SitsAt.tensor_left {D f g : CExpr P.R.signature} {o : ℕ} (h : SitsAt Cat wsr D (.tensor f g) o) :
    SitsAt Cat wsr D f o :=
  ⟨fun p hp => h.1 p (by simp [compPairs, hp]), fun e he => h.2.1 e (by simp [leavesFrom, he]),
    fun x y φ hj => h.2.2 x y φ (Or.inl hj)⟩

theorem SitsAt.tensor_right {D f g : CExpr P.R.signature} {o : ℕ} (h : SitsAt Cat wsr D (.tensor f g) o) :
    SitsAt Cat wsr D g (o + leafCount f) :=
  ⟨fun p hp => h.1 p (by simp [compPairs, hp]), fun e he => h.2.1 e (by simp [leavesFrom, he]),
    fun x y φ hj => h.2.2 x y φ (Or.inr hj)⟩

/-- The middle of a composite at the leaf `o` of `D` is a band of `D`. -/
theorem SitsAt.band {D f g : CExpr P.R.signature} {o : ℕ} (h : SitsAt Cat wsr D (.comp f g) o) :
    ((runTgt (Cat.plusProgram wsr) f o).map Prod.fst, (runSrc (Cat.plusProgram wsr) g (o + leafCount f)).map Prod.fst) ∈
      compPairs (Cat.plusProgram wsr) D 0 :=
  h.1 _ (by simp [compPairs])

/-- **A set of letters constant across the bands** of an expression. -/
def BandsConst (D : CExpr P.R.signature) (C : ℕ × ℕ → Prop) : Prop :=
  ∀ p ∈ compPairs (Cat.plusProgram wsr) D 0, ∀ (k : ℕ) (x y : ℕ × ℕ), p.1[k]? = some x → p.2[k]? = some y → (C x ↔ C y)

theorem bandsConst_comp {D f g : CExpr P.R.signature} {o : ℕ} {C : ℕ × ℕ → Prop} (hb : BandsConst (Cat := Cat) (wsr := wsr) D C)
    (h : SitsAt Cat wsr D (.comp f g) o) :
    ∀ k (h₁ : k < (runTgt (Cat.plusProgram wsr) f o).length)
      (h₂ : k < (runSrc (Cat.plusProgram wsr) g (o + leafCount f)).length),
      (C (runTgt (Cat.plusProgram wsr) f o)[k].1 ↔ C (runSrc (Cat.plusProgram wsr) g (o + leafCount f))[k].1) :=
  fun k h₁ h₂ => hb _ h.band k _ _ (by simp [List.getElem?_map, List.getElem?_eq_getElem h₁])
    (by simp [List.getElem?_map, List.getElem?_eq_getElem h₂])

/-- **The balance of a composite of parts** (Lemma 14.55, Stage A): when a set of letters is constant across the bands
of the expression `D` in which the composite sits, and every part has imbalance at most `0`, with `Good` when it is
`0`, the composite has imbalance at most `0`, and when it is `0` every part is `Good`. -/
theorem term_balance {C : ℕ × ℕ → Prop} {wt : Fin P.R.letters → ℤ} (Good : Piece P × ℕ → Prop)
    {D : CExpr P.R.signature} (hb : BandsConst (Cat := Cat) (wsr := wsr) D C) :
    ∀ (t : Term Letter (Piece P)) (o : ℕ) {U V : List (Fin P.R.letters)}, SitsAt Cat wsr D (flatten Cat wsr t) o →
    CExpr.Typed P.X (Cat.plusProgram wsr) (flatten Cat wsr t) U V →
    (∀ p ∈ atomsAt Cat wsr t o, ∀ U' V', CExpr.Typed P.X (Cat.plusProgram wsr) p.1.expr U' V' →
      SitsAt Cat wsr D p.1.expr p.2 →
      imb C wt (Cat.plusProgram wsr) p.1.expr p.2 U' V' ≤ 0 ∧
        (imb C wt (Cat.plusProgram wsr) p.1.expr p.2 U' V' = 0 → Good p)) →
    imb C wt (Cat.plusProgram wsr) (flatten Cat wsr t) o U V ≤ 0 ∧
      (imb C wt (Cat.plusProgram wsr) (flatten Cat wsr t) o U V = 0 → ∀ p ∈ atomsAt Cat wsr t o, Good p)
  | .atom a, o, U, V, hs, ht, ha => by
      obtain ⟨h1, h2⟩ := ha (a, o) (by simp [atomsAt]) U V ht hs
      refine ⟨h1, fun h0 p hp => ?_⟩
      simp only [atomsAt, List.mem_singleton] at hp
      subst hp
      exact h2 h0
  | .ident w, o, U, V, hs, ht, ha => by
      have := imb_idPorts (C := C) (wt := wt) (leafPorts Cat wsr w) o ht
      exact ⟨by simp only [flatten] at this ⊢; omega, fun _ p hp => by simp [atomsAt] at hp⟩
  | .comp f g, o, U, V, hs, ht, ha => by
      obtain ⟨M, hf, hg⟩ := typed_comp_inv ht
      have e := imb_comp (C := C) (wt := wt) hf hg (bandsConst_comp hb hs)
      obtain ⟨a1, a2⟩ := term_balance Good hb f o hs.comp_left hf
        (fun p hp => ha p (by simp [atomsAt, hp]))
      obtain ⟨b1, b2⟩ := term_balance Good hb g _ hs.comp_right hg
        (fun p hp => ha p (by simp [atomsAt, hp]))
      simp only [flatten] at e ⊢
      refine ⟨by omega, fun h0 p hp => ?_⟩
      simp only [atomsAt, List.mem_append] at hp
      rcases hp with hp | hp
      · exact a2 (by omega) p hp
      · exact b2 (by omega) p hp
  | .tensor f g, o, U, V, hs, ht, ha => by
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, hf, hg⟩ := typed_tensor_inv ht
      have e := imb_tensor (C := C) (wt := wt) (g := flatten Cat wsr g) (o := o) (U₂ := U₂) (V₂ := V₂) hf
      obtain ⟨a1, a2⟩ := term_balance Good hb f o hs.tensor_left hf
        (fun p hp => ha p (by simp [atomsAt, hp]))
      obtain ⟨b1, b2⟩ := term_balance Good hb g _ hs.tensor_right hg
        (fun p hp => ha p (by simp [atomsAt, hp]))
      simp only [flatten] at e ⊢
      refine ⟨by omega, fun h0 p hp => ?_⟩
      simp only [atomsAt, List.mem_append] at hp
      rcases hp with hp | hp
      · exact a2 (by omega) p hp
      · exact b2 (by omega) p hp

end Terms

/-! ## Expressions of blocks -/

section Blocks

variable {P : PlusData} (Cat : PlusCatalogue P) (wsr : WordProgram)

/-- **An expression of identities, cups, caps, crossings and blocks** of the kind `B`. -/
inductive BlocksOf (B : CExpr P.R.signature → Prop) : CExpr P.R.signature → Prop
  | identity (p : ℕ × Bool) : BlocksOf B (.identity p)
  | cup (p : ℕ × Bool) : BlocksOf B (.cup p)
  | cap (p : ℕ × Bool) : BlocksOf B (.cap p)
  | table (l : ℕ) (s t : ℕ × Bool) : BlocksOf B (.table l s t)
  | block {c : CExpr P.R.signature} : B c → BlocksOf B c
  | comp {f g : CExpr P.R.signature} : BlocksOf B f → BlocksOf B g → BlocksOf B (.comp f g)
  | tensor {f g : CExpr P.R.signature} : BlocksOf B f → BlocksOf B g → BlocksOf B (.tensor f g)

/-- **An expression of blocks, each `Good` at its first leaf**, the expression starting at the leaf `o`. -/
inductive BlocksGoodAt (B : CExpr P.R.signature → Prop) (Good : CExpr P.R.signature → ℕ → Prop) :
    CExpr P.R.signature → ℕ → Prop
  | identity (p : ℕ × Bool) (o : ℕ) : BlocksGoodAt B Good (.identity p) o
  | cup (p : ℕ × Bool) (o : ℕ) : BlocksGoodAt B Good (.cup p) o
  | cap (p : ℕ × Bool) (o : ℕ) : BlocksGoodAt B Good (.cap p) o
  | table (l : ℕ) (s t : ℕ × Bool) (o : ℕ) : BlocksGoodAt B Good (.table l s t) o
  | block {c : CExpr P.R.signature} {o : ℕ} : B c → Good c o → BlocksGoodAt B Good c o
  | comp {f g : CExpr P.R.signature} {o : ℕ} : BlocksGoodAt B Good f o → BlocksGoodAt B Good g (o + leafCount f) →
      BlocksGoodAt B Good (.comp f g) o
  | tensor {f g : CExpr P.R.signature} {o : ℕ} : BlocksGoodAt B Good f o → BlocksGoodAt B Good g (o + leafCount f) →
      BlocksGoodAt B Good (.tensor f g) o

/-- **A crossing of a colour letter** `Y A → A Y` with the string of a port of the program. -/
def ColCross (s t : ℕ × Bool) : Prop :=
  s.2 = false ∧ t.2 = false ∧ ∃ q < Cat.n1 wsr, ∃ b sc cc : Bool,
    s.1 = Cat.catAddr wsr q b sc cc true ∧ t.1 = Cat.catAddr wsr q b sc cc false

/-- **The crossings of an expression are crossings of colour letters.** -/
def ColTables (D : CExpr P.R.signature) : Prop :=
  ∀ (o l : ℕ) (s t : ℕ × Bool), (o, CExpr.table l s t) ∈ leavesFrom D 0 → ColCross Cat wsr s t

variable {Cat wsr}

theorem ColCross.goodTable {s t : ℕ × Bool} (h : ColCross Cat wsr s t) : Cat.GoodTable wsr s t := by
  obtain ⟨h1, h2, q, hq, b, sc, cc, e1, e2⟩ := h
  exact ⟨h1, h2, q, hq, b, Or.inl ⟨sc, cc, e1, e2⟩⟩

/-- The words of a crossing of a colour letter: `Y A` and `A Y`, continued by the rotation. -/
theorem ColCross.words {s t : ℕ × Bool} (h : ColCross Cat wsr s t) : ∃ (Y : Word) (A : Letter),
    portWordAt (Cat.plusProgram wsr) s = Y ++ [A] ∧ portWordAt (Cat.plusProgram wsr) t = A :: Y ∧
      (∃ sc cc, A = Cat.colourLetter sc cc) ∧
      ∀ j, tableCont (Cat.plusProgram wsr) s (Y.length + 1) j = (j + Y.length) % (Y.length + 1) := by
  obtain ⟨s2, t2, q, hq, b, sc, cc, s1, t1⟩ := h
  obtain ⟨s1', s2'⟩ := s
  obtain ⟨t1', t2'⟩ := t
  simp only at s2 t2 s1 t1
  subst s2 t2 s1 t1
  refine ⟨(Cat.plusProgram wsr).word (Cat.portNode wsr q b), Cat.colourLetter sc cc, ?_, ?_, ⟨sc, cc, rfl⟩, ?_⟩
  · simp [portWordAt, Cat.word_catAddr wsr q hq]
  · simp [portWordAt, Cat.word_catAddr wsr q hq]
  · intro j
    simp only [tableCont, Bool.false_eq_true, ite_false]
    rw [PlusCatalogue.node_catAddr wsr q hq b sc cc]
    simp only [Cat.word_leafAddr wsr _ (Cat.colourLetter_mem sc cc), List.length_singleton, ite_true]
    congr 1

end Blocks

section Balance

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record} {C : ℕ × ℕ → Prop} {wt : Fin P.R.letters → ℤ}

theorem imb_cup (hw : WeightOK Cat wt) (hl : Cat.WordsListed r.program) (p : ℕ × Bool) (o : ℕ)
    {U V : List (Fin P.R.letters)} (h : CExpr.Typed P.X (Cat.plusProgram r.program) (.cup (S := P.R.signature) p) U V) :
    imb C wt (Cat.plusProgram r.program) (.cup (S := P.R.signature) p) o U V = 0 := by
  obtain ⟨rfl, rfl⟩ := typed_cup_inv h
  have hb := cup_balance (C := C) hw hl o p
  simp only [imb, runTgt, runSrc, slotSum_nil_left, sub_zero]
  exact hb

theorem imb_cap (hw : WeightOK Cat wt) (hl : Cat.WordsListed r.program) (p : ℕ × Bool) (o : ℕ)
    {U V : List (Fin P.R.letters)} (h : CExpr.Typed P.X (Cat.plusProgram r.program) (.cap (S := P.R.signature) p) U V) :
    imb C wt (Cat.plusProgram r.program) (.cap (S := P.R.signature) p) o U V = 0 := by
  obtain ⟨rfl, rfl⟩ := typed_cap_inv h
  have hb := cap_balance (C := C) hw hl o p
  simp only [imb, runTgt, runSrc, slotSum_nil_right, zero_sub, neg_eq_zero]
  exact hb

/-- **A crossing of a colour letter has imbalance zero** when `C` is constant along its continuations. -/
theorem imb_colCross {l : ℕ} {s t : ℕ × Bool} (hx : ColCross Cat r.program s t) (o : ℕ)
    {U V : List (Fin P.R.letters)} (h : CExpr.Typed P.X (Cat.plusProgram r.program) (.table (S := P.R.signature) l s t) U V)
    (hC : ∀ x y φ, RunJoins (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o x y φ →
      (C x ↔ C y)) :
    imb C wt (Cat.plusProgram r.program) (.table (S := P.R.signature) l s t) o U V = 0 := by
  obtain ⟨rfl, rfl⟩ := typed_table_inv h
  obtain ⟨Y, A, hs, ht, -, hcont⟩ := hx.words
  have := table_balance (wt := wt) (Y := Y) (A := A) (B := A) hs ht hcont rfl hC
  simp only [imb]
  rw [this, sub_self]

/-- **The balance of an expression of blocks** (Lemma 14.55, Stage A): when `C` is constant across the bands and along
the crossings of the expression `D` in which it sits, the crossings of `D` are crossings of colour letters, and every
block has imbalance at most `0`, `Good` when it is `0`, the expression has imbalance at most `0`, and when it is `0`
every block is `Good`. -/
theorem blocks_balance (hw : WeightOK Cat wt) (hl : Cat.WordsListed r.program)
    {B : CExpr P.R.signature → Prop} (Good : CExpr P.R.signature → ℕ → Prop) {D : CExpr P.R.signature}
    (hb : BandsConst (Cat := Cat) (wsr := r.program) D C) (hx : ColTables Cat r.program D)
    (htab : ∀ (o l : ℕ) (s t : ℕ × Bool), (o, CExpr.table l s t) ∈ leavesFrom D 0 →
      ∀ x y φ, RunJoins (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o x y φ → (C x ↔ C y))
    (hB : ∀ (c : CExpr P.R.signature) (o : ℕ) (U V : List (Fin P.R.letters)), B c →
      SitsAt Cat r.program D c o → CExpr.Typed P.X (Cat.plusProgram r.program) c U V →
      imb C wt (Cat.plusProgram r.program) c o U V ≤ 0 ∧
        (imb C wt (Cat.plusProgram r.program) c o U V = 0 → Good c o)) :
    ∀ {c : CExpr P.R.signature}, BlocksOf B c → ∀ (o : ℕ) {U V : List (Fin P.R.letters)},
    SitsAt Cat r.program D c o → CExpr.Typed P.X (Cat.plusProgram r.program) c U V →
    imb C wt (Cat.plusProgram r.program) c o U V ≤ 0 ∧
      (imb C wt (Cat.plusProgram r.program) c o U V = 0 → BlocksGoodAt B Good c o) := by
  intro c hc
  induction hc with
  | identity p =>
      intro o U V _ ht
      rw [imb_identity p o U V ht]
      exact ⟨le_refl _, fun _ => .identity p o⟩
  | cup p =>
      intro o U V _ ht
      rw [imb_cup hw hl p o ht]
      exact ⟨le_refl _, fun _ => .cup p o⟩
  | cap p =>
      intro o U V _ ht
      rw [imb_cap hw hl p o ht]
      exact ⟨le_refl _, fun _ => .cap p o⟩
  | table l s t =>
      intro o U V hs ht
      have hm : (o, CExpr.table l s t) ∈ leavesFrom D 0 := hs.2.1 _ (by simp [leavesFrom])
      rw [imb_colCross (hx o l s t hm) o ht (htab o l s t hm)]
      exact ⟨le_refl _, fun _ => .table l s t o⟩
  | block h =>
      rename_i c
      intro o U V hs ht
      obtain ⟨h1, h2⟩ := hB c o U V h hs ht
      exact ⟨h1, fun h0 => .block h (h2 h0)⟩
  | @comp f g _ _ ihf ihg =>
      intro o U V hs ht
      obtain ⟨M, hf, hg⟩ := typed_comp_inv ht
      have e := imb_comp (C := C) (wt := wt) hf hg (bandsConst_comp hb hs)
      obtain ⟨a1, a2⟩ := ihf o hs.comp_left hf
      obtain ⟨b1, b2⟩ := ihg _ hs.comp_right hg
      exact ⟨by omega, fun h0 => .comp (a2 (by omega)) (b2 (by omega))⟩
  | @tensor f g _ _ ihf ihg =>
      intro o U V hs ht
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, hf, hg⟩ := typed_tensor_inv ht
      have e := imb_tensor (C := C) (wt := wt) (g := g) (o := o) (U₂ := U₂) (V₂ := V₂) hf
      obtain ⟨a1, a2⟩ := ihf o hs.tensor_left hf
      obtain ⟨b1, b2⟩ := ihg _ hs.tensor_right hg
      exact ⟨by omega, fun h0 => .tensor (a2 (by omega)) (b2 (by omega))⟩

end Balance

/-! ## The bit of a letter -/

section Bit

variable {P : PlusData} (Cat : PlusCatalogue P) (wsr : WordProgram)

/-- **The bit of a letter** for the letter `x₀` of the expression `D`: linked to `x₀` by a chain of letters, and off
the colour wires. -/
def Bit (D : CExpr P.R.signature) (x₀ x : ℕ × ℕ) : Prop :=
  StepLinked (Cat.plusProgram wsr) D x₀ x ∧ ¬ ColourTurnC Cat wsr D x

variable {Cat wsr}

/-- The joins of a leaf are joins of the expression. -/
theorem runJoins_of_leafAt {ws : WordProgram} : ∀ (D : CExpr P.R.signature) (o' : ℕ) {o : ℕ} {e : CExpr P.R.signature},
    (o, e) ∈ leavesFrom D o' → ∀ {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws e o x y φ → RunJoins ws D o' x y φ
  | .comp f g, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (runJoins_of_leafAt f o' h hj)
      · exact Or.inr (Or.inl (runJoins_of_leafAt g _ h hj))
  | .tensor f g, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (runJoins_of_leafAt f o' h hj)
      · exact Or.inr (runJoins_of_leafAt g _ h hj)
  | .occ _, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .read _, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .table _ _ _, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .identity _, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .cup _, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .cap _, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj
  | .select _, o', o, e, h, x, y, φ, hj => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hj

/-- **The colour bit is constant along the joins** of an expression with its colour facts (`SlotsOK`). -/
theorem colour_runJoins {D : CExpr P.R.signature} {U V : List (Fin P.R.letters)}
    (h : SlotsOK Cat wsr (leavesFrom D 0) D 0 U V) :
    ∀ x y φ, RunJoins (Cat.plusProgram wsr) D 0 x y φ → (ColourTurnC Cat wsr D x ↔ ColourTurnC Cat wsr D y) := by
  intro x y φ hj
  unfold ColourTurnC
  rw [h.2.2.2.2 x y φ hj]

/-- **The bit is constant across the bands** when the colour bit is constant along the joins. -/
theorem bit_bandsConst {D : CExpr P.R.signature} (x₀ : ℕ × ℕ)
    (hcol : ∀ x y φ, RunJoins (Cat.plusProgram wsr) D 0 x y φ → (ColourTurnC Cat wsr D x ↔ ColourTurnC Cat wsr D y)) :
    BandsConst (Cat := Cat) (wsr := wsr) D (Bit Cat wsr D x₀) := by
  intro p hp k x y hx hy
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hs : StepJoins (Cat.plusProgram wsr) (plusPasses (Cat.plusProgram wsr)) D (.band i k) x y :=
    ⟨p.1, p.2, hi, hx, hy⟩
  obtain ⟨φ, hφ⟩ := runJoins_of_compPairs (Cat.plusProgram wsr) D 0 hp hx hy
  have hl : StepLinked (Cat.plusProgram wsr) D x y := .rel _ _ ⟨_, hs⟩
  refine and_congr ⟨fun h => .trans _ _ _ h hl, fun h => .trans _ _ _ h (.symm _ _ hl)⟩ (not_congr (hcol x y φ hφ))

theorem isColour_colourLetter' (s c : Bool) : Cat.isColour (Cat.colourLetter s c) = true := by
  cases s <;> cases c <;> simp [PlusCatalogue.isColour, PlusCatalogue.colourLetter]

/-- **The bit is constant along a crossing of a colour letter**: the passed letters are steps of the chains, and the
colour letter is on a colour wire at both ends. -/
theorem bit_colCross (hinj : Cat.LettersApart) {D : CExpr P.R.signature} (x₀ : ℕ × ℕ)
    (hcol : ∀ x y φ, RunJoins (Cat.plusProgram wsr) D 0 x y φ → (ColourTurnC Cat wsr D x ↔ ColourTurnC Cat wsr D y))
    {o l : ℕ} {s t : ℕ × Bool} (hm : (o, CExpr.table l s t) ∈ leavesFrom D 0) (hx : ColCross Cat wsr s t) :
    ∀ x y φ, RunJoins (Cat.plusProgram wsr) (CExpr.table (S := P.R.signature) l s t) o x y φ →
      (Bit Cat wsr D x₀ x ↔ Bit Cat wsr D x₀ y) := by
  intro x y φ hj
  have hD := runJoins_of_leafAt D 0 hm hj
  obtain ⟨Y, A, hs, ht, ⟨sc, cc, rfl⟩, hcont⟩ := hx.words
  obtain ⟨j, hj', rfl, rfl, -⟩ := hj
  rw [ht] at hj'
  simp only [List.length_cons] at hj'
  have hsl : (portWordAt (Cat.plusProgram wsr) s).length = Y.length + 1 := by simp [hs]
  rcases j with _ | j
  · -- the colour letter, on a colour wire at both ends
    have hc : ∀ i, (leafLetterF Cat wsr (CExpr.table l s t) i = some (P.X.letterOf (Cat.colourLetter sc cc))) →
        ColourTurnC Cat wsr D (o, i) := by
      intro i hi
      unfold ColourTurnC
      rw [colAt_of_mem (leavesFrom_nodup D 0) hm i, hi]
      simp only [Option.map_some, Option.getD_some, colF, decide_eq_true_eq]
      rw [colourW_letter hinj (Cat.colourLetter_mem sc cc), isColour_colourLetter']
      rfl
    have h1 : ColourTurnC Cat wsr D (o, (portWordAt (Cat.plusProgram wsr) s).length + 0) :=
      hc _ (by simp [leafLetterF, ht])
    have h2 : ColourTurnC Cat wsr D
        (o, tableCont (Cat.plusProgram wsr) s (portWordAt (Cat.plusProgram wsr) s).length 0) := by
      apply hc
      rw [hsl, hcont, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
      simp [leafLetterF, hs]
    exact ⟨fun h => absurd h1 h.2, fun h => absurd h2 h.2⟩
  · -- a passed letter
    have hp : plusPasses (Cat.plusProgram wsr) l s t (j + 1) := by
      refine ⟨by omega, ?_⟩
      rw [hsl, hcont]
      rw [show j + 1 + Y.length = j + (Y.length + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rfl
    have hs' : StepJoins (Cat.plusProgram wsr) (plusPasses (Cat.plusProgram wsr)) D (.cross o (j + 1))
        (o, tableCont (Cat.plusProgram wsr) s (portWordAt (Cat.plusProgram wsr) s).length (j + 1))
        (o, (portWordAt (Cat.plusProgram wsr) s).length + (j + 1)) :=
      ⟨l, s, t, hm, by rw [ht]; simp; omega, hp, rfl, rfl⟩
    have hl : StepLinked (Cat.plusProgram wsr) D _ _ := Relation.EqvGen.rel _ _ ⟨_, hs'⟩
    exact and_congr ⟨fun h => .trans _ _ _ h (.symm _ _ hl), fun h => .trans _ _ _ h hl⟩ (not_congr (hcol _ _ _ hD))

end Bit

/-! ## The colour facts of an expression of blocks, and the balance at a closed root -/

section Root

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record}

/-- **The colour facts of an expression of blocks** (`SlotsOK`), from those of its blocks: its identities, cups,
caps and crossings of colour letters have them. -/
theorem blocks_slotsOK (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {L : List (ℕ × CExpr P.R.signature)} (hnd : (L.map Prod.fst).Nodup) {B : CExpr P.R.signature → Prop}
    (hB : ∀ (c : CExpr P.R.signature) (o : ℕ) (U V : List (Fin P.R.letters)), B c → (∀ e ∈ leavesFrom c o, e ∈ L) →
      CExpr.Typed P.X (Cat.plusProgram r.program) c U V → SlotsOK Cat r.program L c o U V) :
    ∀ {c : CExpr P.R.signature}, BlocksOf B c → ∀ (o : ℕ) {U V : List (Fin P.R.letters)},
    (∀ e ∈ leavesFrom c o, e ∈ L) →
    (∀ (o' l : ℕ) (s t : ℕ × Bool), (o', CExpr.table l s t) ∈ leavesFrom c o → ColCross Cat r.program s t) →
    CExpr.Typed P.X (Cat.plusProgram r.program) c U V → SlotsOK Cat r.program L c o U V := by
  intro c hc
  induction hc with
  | identity p =>
      intro o U V hsub _ ht
      obtain ⟨rfl, rfl⟩ := typed_identity_inv ht
      exact slots_identity hinj hl hnd p o (hsub _ (by simp [leavesFrom]))
  | cup p =>
      intro o U V hsub _ ht
      obtain ⟨rfl, rfl⟩ := typed_cup_inv ht
      exact slots_cup hinj hl hnd p o (hsub _ (by simp [leavesFrom]))
  | cap p =>
      intro o U V hsub _ ht
      obtain ⟨rfl, rfl⟩ := typed_cap_inv ht
      exact slots_cap hinj hl hnd p o (hsub _ (by simp [leavesFrom]))
  | table l s t =>
      intro o U V hsub hx ht
      obtain ⟨rfl, rfl⟩ := typed_table_inv ht
      exact slots_goodTable hinj hl hnd o (hsub _ (by simp [leavesFrom]))
        (hx o l s t (by simp [leavesFrom])).goodTable
  | block h =>
      rename_i c
      intro o U V hsub _ ht
      exact hB c o U V h hsub ht
  | @comp f g _ _ ihf ihg =>
      intro o U V hsub hx ht
      obtain ⟨M, hf, hg⟩ := typed_comp_inv ht
      exact slotsOK_comp (ihf o (fun e he => hsub e (by simp [leavesFrom, he]))
          (fun o' l s t he => hx o' l s t (by simp [leavesFrom, he])) hf)
        (ihg _ (fun e he => hsub e (by simp [leavesFrom, he]))
          (fun o' l s t he => hx o' l s t (by simp [leavesFrom, he])) hg)
  | @tensor f g _ _ ihf ihg =>
      intro o U V hsub hx ht
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, hf, hg⟩ := typed_tensor_inv ht
      exact slotsOK_tensor (ihf o (fun e he => hsub e (by simp [leavesFrom, he]))
          (fun o' l s t he => hx o' l s t (by simp [leavesFrom, he])) hf)
        (ihg _ (fun e he => hsub e (by simp [leavesFrom, he]))
          (fun o' l s t he => hx o' l s t (by simp [leavesFrom, he])) hg)

/-- **Every block of a closed expression of blocks is `Good`** (Lemma 14.55, Stage A): for the bit of a letter `x₀`,
weighed by the orientation, when the colour bit is constant along the joins, the crossings are crossings of colour
letters, and every block has imbalance at most `0`, `Good` when it is `0`. -/
theorem bit_blocks_closed (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {B : CExpr P.R.signature → Prop} (Good : CExpr P.R.signature → ℕ → Prop) {D : CExpr P.R.signature}
    (x₀ : ℕ × ℕ) (hD : BlocksOf B D) (hT : CExpr.Typed P.X (Cat.plusProgram r.program) D [] [])
    (hx : ColTables Cat r.program D)
    (hcol : ∀ x y φ, RunJoins (Cat.plusProgram r.program) D 0 x y φ →
      (ColourTurnC Cat r.program D x ↔ ColourTurnC Cat r.program D y))
    (hB : ∀ (c : CExpr P.R.signature) (o : ℕ) (U V : List (Fin P.R.letters)), B c →
      SitsAt Cat r.program D c o → CExpr.Typed P.X (Cat.plusProgram r.program) c U V →
      imb (Bit Cat r.program D x₀) (orientW Cat) (Cat.plusProgram r.program) c o U V ≤ 0 ∧
        (imb (Bit Cat r.program D x₀) (orientW Cat) (Cat.plusProgram r.program) c o U V = 0 → Good c o)) :
    BlocksGoodAt B Good D 0 := by
  have h := blocks_balance (weightOK_orient hinj) hl Good (bit_bandsConst x₀ hcol) hx
    (fun o l s t hm => bit_colCross hinj x₀ hcol hm (hx o l s t hm)) hB hD 0 (subAt_self D) hT
  exact h.2 (by simp [imb])

end Root

/-! ## The crossings of colour letters of an expression -/

section ColTablesAt

variable {P : PlusData} {Cat : PlusCatalogue P} {wsr : WordProgram}

/-- **The crossings of an expression** whose first leaf is `o` are crossings of colour letters. -/
def ColTablesAt (Cat : PlusCatalogue P) (wsr : WordProgram) (c : CExpr P.R.signature) (o : ℕ) : Prop :=
  ∀ (o' l : ℕ) (s t : ℕ × Bool), (o', CExpr.table l s t) ∈ leavesFrom c o → ColCross Cat wsr s t

theorem colTables_iff (D : CExpr P.R.signature) : ColTables Cat wsr D ↔ ColTablesAt Cat wsr D 0 := Iff.rfl

theorem colTablesAt_comp {f g : CExpr P.R.signature} {o : ℕ} (hf : ColTablesAt Cat wsr f o)
    (hg : ColTablesAt Cat wsr g (o + leafCount f)) : ColTablesAt Cat wsr (.comp f g) o := by
  intro o' l s t h
  simp only [leavesFrom, List.mem_append] at h
  exact h.elim (hf o' l s t) (hg o' l s t)

theorem colTablesAt_tensor {f g : CExpr P.R.signature} {o : ℕ} (hf : ColTablesAt Cat wsr f o)
    (hg : ColTablesAt Cat wsr g (o + leafCount f)) : ColTablesAt Cat wsr (.tensor f g) o := by
  intro o' l s t h
  simp only [leavesFrom, List.mem_append] at h
  exact h.elim (hf o' l s t) (hg o' l s t)

theorem ColTablesAt.comp_left {f g : CExpr P.R.signature} {o : ℕ} (h : ColTablesAt Cat wsr (.comp f g) o) :
    ColTablesAt Cat wsr f o := fun o' l s t he => h o' l s t (by simp [leavesFrom, he])

theorem ColTablesAt.comp_right {f g : CExpr P.R.signature} {o : ℕ} (h : ColTablesAt Cat wsr (.comp f g) o) :
    ColTablesAt Cat wsr g (o + leafCount f) := fun o' l s t he => h o' l s t (by simp [leavesFrom, he])

theorem ColTablesAt.tensor_left {f g : CExpr P.R.signature} {o : ℕ} (h : ColTablesAt Cat wsr (.tensor f g) o) :
    ColTablesAt Cat wsr f o := fun o' l s t he => h o' l s t (by simp [leavesFrom, he])

theorem ColTablesAt.tensor_right {f g : CExpr P.R.signature} {o : ℕ} (h : ColTablesAt Cat wsr (.tensor f g) o) :
    ColTablesAt Cat wsr g (o + leafCount f) := fun o' l s t he => h o' l s t (by simp [leavesFrom, he])

/-- A leaf other than a crossing has no crossing. -/
theorem colTablesAt_leaf {c : CExpr P.R.signature} (hc : ∀ l s t, c ≠ .table l s t)
    (hc1 : ∀ f g, c ≠ .comp f g) (hc2 : ∀ f g, c ≠ .tensor f g) (o : ℕ) : ColTablesAt Cat wsr c o := by
  intro o' l s t h
  cases c <;> simp_all [leavesFrom]

/-- **The crossing of a colour letter with a port of the program** is a crossing of a colour letter. -/
theorem colCross_crossProgram (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 wsr) :
    ColCross Cat wsr (Cat.catAddr wsr p.1 p.2 s c true, false) (Cat.catAddr wsr p.1 p.2 s c false, false) :=
  ⟨rfl, rfl, p.1, hp, p.2, s, c, rfl, rfl⟩

theorem colTablesAt_crossProgram (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 wsr) (o : ℕ) :
    ColTablesAt Cat wsr (Cat.crossProgram wsr s c p) o := by
  intro o' l s' t h
  simp only [PlusCatalogue.crossProgram, leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at h
  obtain ⟨-, -, rfl, rfl⟩ := h
  exact colCross_crossProgram s c hp

end ColTablesAt

end SymPlGH.Paper.Section14Composite
