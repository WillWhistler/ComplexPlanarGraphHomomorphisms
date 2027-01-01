module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBeyondStage

/-!
# The unshaded bigon on records: the program and the fixed tensors after the vacuum step (Theorem 14.10)

The program nodes written by the vacuum step are letters of listed letters, duals and concatenations of earlier nodes
(the joined crossing, the dual of `M` and the letter of the right wire on the disk, the dual chains of the rotations,
the letters of the wires of the gathering map), so every node of the program still writes a nonempty word of listed
letters (`ProgOKvi`). The fixed tensors and maps written stand at most at six letters: the base vectors at one, the
box `1` at none, the gathering map at the wires of two forms and `M` (`ArityOKvi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- Every node of the program writes a nonempty word of listed letters. -/
def ProgOKvi (letters : List ℕ) (ws : WordProgram) : Prop :=
  ∀ p < ws.length, ws.word p ≠ [] ∧ MagicBlocks.OnWord letters (ws.word p)

/-- A node written after `b` nodes: a listed letter, or the dual or the concatenation of earlier nodes. -/
def VacWordOK (letters : List ℕ) (b : ℕ) : WordNode ℕ ℕ → Prop
  | .letter a _ => a ∈ letters
  | .cat x y => x < b ∧ y < b
  | .dual x => x < b
  | .empty => False

theorem progOK_snoc {letters : List ℕ} {ws : WordProgram} (h : ProgOKvi letters ws) {n : WordNode ℕ ℕ}
    (hn : VacWordOK letters ws.length n) : ProgOKvi letters (ws ++ [n]) := by
  intro p hp
  simp only [List.length_append, List.length_singleton] at hp
  by_cases hlt : p < ws.length
  · rw [WordProgram.word_append _ _ hlt]; exact h p hlt
  · have : p = ws.length := by omega
    subst this
    rw [word_snoc]
    rcases n with _ | ⟨a, o⟩ | ⟨x, y⟩ | x
    · exact absurd hn id
    · refine ⟨by simp [WordNode.read], ?_⟩
      intro z hz; simp only [WordNode.read, List.mem_singleton] at hz; subst hz; exact hn
    · obtain ⟨hx, hy⟩ := hn
      refine ⟨by simp only [WordNode.read]; intro e; exact (h x hx).1 (List.append_eq_nil_iff.mp e).1, ?_⟩
      intro z hz
      simp only [WordNode.read, List.mem_append] at hz
      rcases hz with hz | hz
      · exact (h x hx).2 z hz
      · exact (h y hy).2 z hz
    · refine ⟨?_, MapClosure.onWord_dual (h x hn).2⟩
      simp only [WordNode.read]
      intro e; apply (h x hn).1
      have := congrArg List.length e
      simp only [WordNode.dualWord, List.length_map, List.length_reverse, List.length_nil] at this
      exact List.length_eq_zero_iff.mp this

theorem progOK_append {letters : List ℕ} : ∀ {ws : WordProgram} (more : WordProgram), ProgOKvi letters ws →
    (∀ k (hk : k < more.length), VacWordOK letters (ws.length + k) more[k]) → ProgOKvi letters (ws ++ more)
  | ws, [], h, _ => by simpa using h
  | ws, n :: more, h, hm => by
    have h₁ := progOK_snoc h (hm 0 (by simp))
    have := progOK_append (ws := ws ++ [n]) more h₁ fun k hk => by
      have := hm (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    simpa using this

/-- The nodes of a dual chain are duals and concatenations. -/
theorem dualChain_shape (r : Record) : ∀ (Y : List RItem) (base : ℕ), ∀ n ∈ (dualChain r base Y).1,
    (∃ x, n = .dual x) ∨ ∃ x y, n = .cat x y
  | [], _, n, hn => by simp [dualChain] at hn
  | [it], base, n, hn => by
    simp only [dualChain, dualItemNode] at hn
    split at hn
    · simp at hn
    · simp only [List.mem_singleton] at hn; exact Or.inl ⟨_, hn⟩
  | it :: it' :: rest, base, n, hn => by
    simp only [dualChain, List.mem_append, List.mem_singleton] at hn
    rcases hn with (hn | hn) | hn
    · exact dualChain_shape r (it' :: rest) base n hn
    · simp only [dualItemNode] at hn
      split at hn
      · simp at hn
      · simp only [List.mem_singleton] at hn; exact Or.inl ⟨_, hn⟩
    · exact Or.inr ⟨_, _, hn⟩

theorem dualChain_ok (r : Record) (letters : List ℕ) (Y : List RItem) (base : ℕ) (hY : ∀ it ∈ Y, it.node < base) :
    ∀ k (hk : k < (dualChain r base Y).1.length), VacWordOK letters (base + k) (dualChain r base Y).1[k] := by
  intro k hk
  have h₁ := (dualChain_refs r Y base hY).1 k hk
  rcases dualChain_shape r Y base _ (List.getElem_mem hk) with ⟨x, e⟩ | ⟨x, y, e⟩
  · rw [e] at h₁ ⊢; exact h₁
  · rw [e] at h₁ ⊢; exact h₁

theorem wireNodes_ok (K : RecordKit) {letters : List ℕ} {bank : Bool → ℕ → Prop}
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (os : List (Option ℕ))
    (hos : ∀ o ∈ os, ∃ s, OptBank bank s o) (base : ℕ) :
    ∀ k (hk : k < (wireNodes K os).length), VacWordOK letters (base + k) (wireNodes K os)[k] := by
  intro k hk
  simp only [wireNodes, List.getElem_map]
  have hm : (os.flatMap Option.toList)[k]'(by simpa [wireNodes] using hk) ∈ os.flatMap Option.toList :=
    List.getElem_mem _
  obtain ⟨o, ho, hb⟩ := List.mem_flatMap.mp hm
  obtain ⟨s, hs⟩ := hos o ho
  exact hbl s _ (hs _ (by simpa using hb))

/-- The fixed tensors and maps of the expressions stand at most at `K.arity` letters. -/
def ArityOKvi (K : RecordKit) (R : Record) : Prop :=
  ∀ e ∈ R.exprs, match e with
    | .fixed _ s g => (legWord R.program s).length + (legWord R.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord R.program s).length + (legWord R.program g).length ≤ K.arity
    | _ => True

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem arity_extend {s R : Record} (hext : s.Extends R) (hP : VacProg s) (hA : ArityOKvi K s) {D : List ENode}
    (he : R.exprs = s.exprs ++ D)
    (hD : ∀ e ∈ D, match e with
      | .fixed _ s g => (legWord R.program s).length + (legWord R.program g).length ≤ K.arity
      | .fixedMap _ s g => (legWord R.program s).length + (legWord R.program g).length ≤ K.arity
      | _ => True) : ArityOKvi K R :=
  fixedArity_extend hext hP.2 hA he hD

theorem length_legWord_wireAddrs (K : RecordKit) (os : List (Option ℕ)) (ws more : WordProgram) :
    (legWord (ws ++ wireNodes K os ++ more) (wireAddrs ws.length os)).length = (os.flatMap Option.toList).length := by
  rw [legWord_wireAddrs]; simp

theorem length_flatMap_toList_two (a b : Option ℕ) : ([a, b].flatMap Option.toList).length ≤ 2 := by
  cases a <;> cases b <;> simp

/-- **A rotation keeps the program and the fixed tensors.** -/
theorem vacRot_progArity (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem)
    (rf : Record × BVForm) (hP : VacProg rf.1) (hpr : ProgOKvi letters rf.1.program) (hA : ArityOKvi K rf.1)
    (hYn : ∀ it ∈ Y, it.node < rf.1.program.length) :
    ProgOKvi letters (vacRotStep ops r₀ Y rf).1.program ∧ ArityOKvi K (vacRotStep ops r₀ Y rf).1 := by
  by_cases hY : Y = []
  · subst hY; simp only [vacRotStep, ↓reduceIte]; exact ⟨hpr, hA⟩
  · rw [vacRotStep_eq ops r₀ hY rf]
    have hext := (vacPushWords_extends rf.1 (dualChain r₀ rf.1.program.length Y).1).vacTrans
      (pushExprs_extends _ (rotateNodes ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1) rf.2
        (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y)))
    refine ⟨?_, arity_extend hext hP hA (D := rotateNodes ops (rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1)
      rf.2 (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y)) (by rw [Record.pushExprs_exprs]; rfl) ?_⟩
    · simp only [Record.pushExprs_program, Record.vacPushWords]
      exact progOK_append _ hpr (dualChain_ok r₀ letters Y _ hYn)
    · intro e he
      simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · cases rf.2.right <;> trivial
      · cases rf.2.left <;> trivial
      · trivial
      · trivial
      · trivial

/-- **The juxtaposition with `β_N` keeps the program and the fixed tensors.** -/
theorem vacJuxt_progArity (ops : KitFormOps K Kt letters bank Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters)
    {N pA : ℕ} (rf : Record × BVForm) (hP : VacProg rf.1) (hpr : ProgOKvi letters rf.1.program)
    (hA : ArityOKvi K rf.1) (hR : OptBank bank true rf.2.right) (hL : OptBank bank false rf.2.left)
    (hN : bank false N) (hpA : pA < rf.1.program.length) (hpw : rf.1.program.word pA = [K.wire N]) :
    ProgOKvi letters (vacJuxtStep ops N pA rf).1.program ∧ ArityOKvi K (vacJuxtStep ops N pA rf).1 := by
  obtain ⟨he, hp, -, -, -⟩ := vacJuxtStep_eq ops N pA rf
  have hext : rf.1.Extends (vacJuxtStep ops N pA rf).1 := ⟨⟨_, hp⟩, ⟨_, he⟩⟩
  have hNo : OptBank bank false (some N) := fun x hx => by cases hx; exact hN
  have hgR := ops.gather_bankR rf.2.right rf.2.left none (some N) hR hL (fun x hx => by cases hx) hNo
  have hgL := ops.gather_bankL rf.2.right rf.2.left none (some N) hR hL (fun x hx => by cases hx) hNo
  refine ⟨?_, arity_extend hext hP hA he ?_⟩
  · rw [hp]
    refine progOK_append _ hpr (wireNodes_ok K hbl _ (fun o ho => ?_) _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨true, hgR⟩
    · exact ⟨false, hgL⟩
    · exact ⟨true, hR⟩
    · exact ⟨false, hL⟩
  · have wA : (vacJuxtStep ops N pA rf).1.program.word pA = [K.wire N] := by rw [hext.word pA hpA, hpw]
    have hpe : (vacJuxtStep ops N pA rf).1.program =
        (rf.1.program ++ wireNodes K [ops.gatherR rf.2.right rf.2.left none (some N),
          ops.gatherL rf.2.right rf.2.left none (some N)]) ++ wireNodes K [rf.2.right, rf.2.left] ++ [] := by
      rw [hp, show [ops.gatherR rf.2.right rf.2.left none (some N), ops.gatherL rf.2.right rf.2.left none (some N),
        rf.2.right, rf.2.left] = [ops.gatherR rf.2.right rf.2.left none (some N),
          ops.gatherL rf.2.right rf.2.left none (some N)] ++ [rf.2.right, rf.2.left] from rfl, wireNodes_append]; simp
    have hpe' : (vacJuxtStep ops N pA rf).1.program = rf.1.program ++ wireNodes K
        [ops.gatherR rf.2.right rf.2.left none (some N), ops.gatherL rf.2.right rf.2.left none (some N)] ++
          wireNodes K [rf.2.right, rf.2.left] := by rw [hpe]; simp
    have hl : (rf.1.program ++ wireNodes K [ops.gatherR rf.2.right rf.2.left none (some N),
        ops.gatherL rf.2.right rf.2.left none (some N)]).length = rf.1.program.length +
        (wireAddrs rf.1.program.length [ops.gatherR rf.2.right rf.2.left none (some N),
          ops.gatherL rf.2.right rf.2.left none (some N)]).length := by
      rw [List.length_append, length_wireNodes, length_wireAddrs]
    intro e he'
    simp only [vacJuxtNodes, juxtNodes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (legWord _ []).length + (legWord _ [pA]).length ≤ K.arity
      simp only [legWord, List.flatMap_nil, List.flatMap_cons, wA]; have := ops.arity_pos; simp; omega
    · show (legWord _ [pA]).length + (legWord _ [pA]).length ≤ K.arity
      simp only [legWord, List.flatMap_nil, List.flatMap_cons, wA]; have := ops.arity_six; simp; omega
    · show (legWord _ _).length + (legWord _ _).length ≤ K.arity
      rw [legWord_append_left]
      have e₁ := length_legWord_wireAddrs K [ops.gatherR rf.2.right rf.2.left none (some N),
        ops.gatherL rf.2.right rf.2.left none (some N)] rf.1.program (wireNodes K [rf.2.right, rf.2.left])
      have e₂ := length_legWord_wireAddrs K [rf.2.right, rf.2.left] (rf.1.program ++ wireNodes K
        [ops.gatherR rf.2.right rf.2.left none (some N), ops.gatherL rf.2.right rf.2.left none (some N)]) []
      rw [← hpe'] at e₁
      rw [← hpe, hl] at e₂
      rw [List.length_append, e₁, e₂]
      have t₁ := length_flatMap_toList_two (ops.gatherR rf.2.right rf.2.left none (some N))
        (ops.gatherL rf.2.right rf.2.left none (some N))
      have t₂ := length_flatMap_toList_two rf.2.right rf.2.left
      have := ops.arity_six
      have e₃ : (legWord (vacJuxtStep ops N pA rf).1.program [pA]).length = 1 := by simp [legWord, wA]
      rw [e₃]
      omega
    · trivial
    · trivial
    · trivial
    · trivial

end Steps

section Chain

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The step of the face beyond keeps the program and the fixed tensors.** -/
theorem vacBeyond_progArity (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (r₀ : Record) (Y₁ Y₂ : List RItem) {N pA : ℕ}
    {r : Record} {fm : BVForm} (hP : VacProg r) (hpr : ProgOKvi letters r.program) (hA : ArityOKvi K r)
    (hf : r.FormSoundAt K Kt fm) (hR : OptBank bank true fm.right)
    (hL : OptBank bank false fm.left) (hN : bank false N) (hpA : pA < r.program.length)
    (hpw : r.program.word pA = [K.wire N])
    (hYn : ∀ it ∈ Y₁ ++ Y₂, it.node < r.program.length ∧ r.program.word it.node = r₀.program.word it.node)
    (hon₁ : MagicBlocks.OnWord letters (Y₁.flatMap r₀.itemWord))
    (hv : (nodeValue K r fm.node).tgt = Y₁.flatMap r₀.itemWord ++ Y₂.flatMap r₀.itemWord)
    (hJ : (nodeValue K r fm.map).tgt = Y₁.flatMap r₀.itemWord ++ Y₂.flatMap r₀.itemWord)
    (hg : Gen (nodeValue K r fm.map)) :
    let rf := vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))
    ProgOKvi letters rf.1.program ∧ ArityOKvi K rf.1 := by
  intro rf
  obtain ⟨a₁, -, a₃, a₄, -, -, -, a₈, a₉, -, -⟩ := vacRotStep_sound' (R := Y₂.flatMap r₀.itemWord) hK hdim PL ops M
    hbl r₀ Y₁ (rf := (r, fm)) hP hf hR hL (fun it hit => hYn it (List.mem_append_left _ hit)) hon₁ hv hJ hg
  obtain ⟨p₁, q₁⟩ := vacRot_progArity ops r₀ Y₁ (r, fm) hP hpr hA fun it hit => (hYn it (List.mem_append_left _ hit)).1
  set rf₁ := vacRotStep ops r₀ Y₁ (r, fm) with hrf₁
  have hpA₁ : pA < rf₁.1.program.length := lt_of_lt_of_le hpA a₉.programLength_le
  have hpw₁ : rf₁.1.program.word pA = [K.wire N] := by rw [a₉.word pA hpA, hpw]
  obtain ⟨p₂, q₂⟩ := vacJuxt_progArity ops hbl rf₁ a₈ p₁ q₁ a₃ a₄ hN hpA₁ hpw₁
  have hch₂ := vacChain_juxt ops N pA rf₁ a₁.1 a₁.2.1
  obtain ⟨he₂, -, -, -, -⟩ := vacJuxtStep_eq ops N pA rf₁
  have hP₂ : VacProg (vacJuxtStep ops N pA rf₁).1 := by
    obtain ⟨b₁, -, -, -, -, -, b₇, -⟩ := vacJuxtStep_sound hK hdim ops M hbl (rf := rf₁) a₈ a₁ a₃ a₄ hN hpA₁ hpw₁
      (by
        obtain ⟨-, -, -, -, a₅, a₆, -, -, -, -, -⟩ := vacRotStep_sound' (R := Y₂.flatMap r₀.itemWord) hK hdim PL ops M
          hbl r₀ Y₁ (rf := (r, fm)) hP hf hR hL (fun it hit => hYn it (List.mem_append_left _ hit)) hon₁ hv hJ hg
        rw [a₅, a₆])
      (by
        obtain ⟨-, -, -, -, -, -, a₇, -, -, -, -⟩ := vacRotStep_sound' (R := Y₂.flatMap r₀.itemWord) hK hdim PL ops M
          hbl r₀ Y₁ (rf := (r, fm)) hP hf hR hL (fun it hit => hYn it (List.mem_append_left _ hit)) hon₁ hv hJ hg
        exact a₇)
    exact b₇
  have ext₂ : r.Extends (vacJuxtStep ops N pA rf₁).1 := a₉.vacTrans ⟨hch₂.program, ⟨_, hch₂.exprs⟩⟩
  exact vacRot_progArity ops r₀ Y₂ _ hP₂ p₂ q₂ fun it hit =>
    lt_of_lt_of_le (hYn it (List.mem_append_right _ hit)).1 ext₂.programLength_le

end Chain

end SymPlGH.Paper.Section14Record
