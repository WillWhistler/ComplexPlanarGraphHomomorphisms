module

public import SymPlGH.Paper.Section14RecordPlusRunsSimRotSidePair

/-!
# The paths of the wires of a simulation

A simulation of the runs of `A` by an expression `B` of identities (`IdLike`: its source is its target, it has no
joins, and its letters are those of its source, distinct), whose new letters are exactly the letters away from a set
`N` of letters of `A` (`Compl`), describes the runs of the letters of `N` (`pathFacts`): every letter of `N` lies on the
run of a letter of the source in `N`; every such letter of the source lies on the run of a letter of the target in
`N`; and two places of the source (of the target) in `N` on one run are equal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Paths

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **An expression of identities**: its source is its target, it has no joins, and its letters are those of its
source, all distinct. -/
structure IdLike (W : WordProgram) (B : CExpr S) : Prop where
  src_eq : runSrc W B 0 = runTgt W B 0
  noJoins : ∀ o x y φ, ¬ RunJoins W B o x y φ
  letters : ∀ x, LetterAt W B 0 x → x ∈ (runSrc W B 0).map Prod.fst
  nodup : ((runSrc W B 0).map Prod.fst).Nodup

/-- **The letters `N` are the letters of `A` away from `N'`.** -/
def Compl (W : WordProgram) (A : CExpr S) (N N' : ℕ × ℕ → Prop) : Prop :=
  ∀ x, LetterAt W A 0 x → (N x ↔ ¬ N' x)

theorem compl_true_false (A : CExpr S) : Compl W A (fun _ => True) (fun _ => False) := fun _ _ => by simp

theorem compl_false_true (A : CExpr S) : Compl W A (fun _ => False) (fun _ => True) := fun _ _ => by simp

theorem Compl.tensor {f g : CExpr S} {N₁ N₁' N₂ N₂' : ℕ × ℕ → Prop} (h₁ : Compl W f N₁ N₁') (h₂ : Compl W g N₂ N₂') :
    Compl W (.tensor f g) (newC (leafCount f) N₁ N₂) (newC (leafCount f) N₁' N₂') := by
  intro x hx
  rcases (runLetter_tensor0 (W := W) f g x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
  · rw [newC_lt hl, newC_lt hl]; exact h₁ x hx
  · rw [← shiftL_unshiftL hl, newC_shift, newC_shift]; exact h₂ _ hx

theorem Compl.comp {f g : CExpr S} {N₁ N₁' N₂ N₂' : ℕ × ℕ → Prop} (h₁ : Compl W f N₁ N₁') (h₂ : Compl W g N₂ N₂') :
    Compl W (.comp f g) (newC (leafCount f) N₁ N₂) (newC (leafCount f) N₁' N₂') := by
  intro x hx
  rcases (runLetter_comp0 W f g x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
  · rw [newC_lt hl, newC_lt hl]; exact h₁ x hx
  · rw [← shiftL_unshiftL hl, newC_shift, newC_shift]; exact h₂ _ hx

theorem IdLike.tgt_nodup {B : CExpr S} (hB : IdLike W B) : ((runTgt W B 0).map Prod.fst).Nodup := by
  rw [← hB.src_eq]; exact hB.nodup

theorem IdLike.letters_tgt {B : CExpr S} (hB : IdLike W B) : ∀ x, LetterAt W B 0 x → x ∈ (runTgt W B 0).map Prod.fst :=
  fun x hx => by rw [← hB.src_eq]; exact hB.letters x hx

theorem IdLike.linked_eq {B : CExpr S} (hB : IdLike W B) {x y : ℕ × ℕ} (h : LinkedAt W B 0 x y) : x = y := by
  induction h with
  | rel a b hab => obtain ⟨φ, h⟩ := hab; exact absurd h (hB.noJoins 0 a b φ)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **An identity layer is absorbed** before an expression whose source it matches. -/
theorem RunSim.absorbId {I B : CExpr S} (hI : IdLike W I) (hlen : (runTgt W I 0).length = (runSrc W B 0).length) :
    RunSim W (.comp I B) B (absorbBack I B W) (fun _ => False) (fun _ => False) ∧
    LiftC (W := W) (.comp I B) B (absorbBack I B W) (fun _ => False) (fun _ => False) :=
  ⟨RunSim.absorb hI.src_eq hI.noJoins hI.letters_tgt hI.tgt_nodup hlen,
    LiftC.absorb hI.src_eq hI.noJoins hI.letters_tgt hI.tgt_nodup hlen⟩

theorem countP_take_lt {α : Type} (p : α → Bool) : ∀ (l : List α) (k k' : ℕ) (hk : k < l.length), k < k' →
    p (l[k]) = true → (l.take k).countP p < (l.take k').countP p
  | [], _, _, hk, _, _ => absurd hk (by simp)
  | a :: l, 0, k' + 1, _, _, hp => by
      simp only [List.getElem_cons_zero] at hp
      simp [hp]
  | a :: l, k + 1, k' + 1, hk, hkk, hp => by
      simp only [List.take_succ_cons, List.countP_cons]
      have := countP_take_lt p l k k' (by simpa using hk) (by omega) (by simpa using hp)
      omega
  | _ :: _, _ + 1, 0, _, hkk, _ => absurd hkk (by omega)

theorem countP_take_inj {α : Type} (p : α → Bool) {l : List α} {k k' : ℕ} {u u' : α} (hu : l[k]? = some u)
    (hu' : l[k']? = some u') (hp : p u = true) (hp' : p u' = true)
    (h : (l.take k).countP p = (l.take k').countP p) : k = k' := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hu'
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := countP_take_lt p l k k' hk hlt hp; omega
  · exact heq
  · have := countP_take_lt p l k' k hk' hgt hp'; omega

theorem nodup_getElem?_inj_pair {l : List (ℕ × ℕ)} (hl : l.Nodup) {i j : ℕ} {x : ℕ × ℕ} (hi : l[i]? = some x)
    (hj : l[j]? = some x) : i = j := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hx⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff hl).mp hx.symm

/-- **The paths of the wires of a simulation** by an expression of identities (see the head of the file). -/
theorem pathFacts {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {N N' : ℕ × ℕ → Prop}
    (h : RunSim W A B back N' (fun _ => False)) (hB : IdLike W B) (hC : Compl W A N N') :
    (∀ x, LetterAt W A 0 x → N x → ∃ vb ∈ runSrc W A 0, N vb.1 ∧ LinkedAt W A 0 x vb.1) ∧
    (∀ vb ∈ runSrc W A 0, N vb.1 → ∃ vb' ∈ runTgt W A 0, N vb'.1 ∧ LinkedAt W A 0 vb.1 vb'.1) ∧
    (∀ (k k' : ℕ) (x x' : ℕ × ℕ) (a a' : Bool), (runSrc W A 0)[k]? = some (x, a) →
      (runSrc W A 0)[k']? = some (x', a') → N x → N x' → LinkedAt W A 0 x x' → k = k') ∧
    (∀ (k k' : ℕ) (x x' : ℕ × ℕ) (a a' : Bool), (runTgt W A 0)[k]? = some (x, a) →
      (runTgt W A 0)[k']? = some (x', a') → N x → N x' → LinkedAt W A 0 x x' → k = k') := by
  have hsrc := h.src
  have htgt := h.tgt
  rw [filt_false] at hsrc htgt
  obtain ⟨ℓ, -, hb⟩ := h.lift
  have srcL : ∀ vb ∈ runSrc W A 0, LetterAt W A 0 vb.1 := fun vb hvb => runSrc_letter (ws := W) A 0 vb hvb
  have tgtL : ∀ vb ∈ runTgt W A 0, LetterAt W A 0 vb.1 := fun vb hvb => runTgt_letter (ws := W) A 0 vb hvb
  -- the place among the letters kept of a kept letter
  have place : ∀ {l : List ((ℕ × ℕ) × Bool)} {k : ℕ} {x : ℕ × ℕ} {a : Bool}, l[k]? = some (x, a) → ¬ N' x →
      ((l.filter (keepP N')).map (fun vb => back vb.1))[(l.take k).countP (keepP N')]? = some (back x) := by
    intro l k x a hk hn
    have := filt_place (N := N') hk hn
    rw [List.getElem?_map] at this ⊢
    cases h' : (l.filter (keepP N'))[(l.take k).countP (keepP N')]? with
    | none => rw [h'] at this; cases this
    | some vb => rw [h'] at this; simp only [Option.map_some, Option.some.injEq] at this ⊢; rw [this]
  refine ⟨fun x hx hN => ?_, fun vb hvb hN => ?_, fun k k' x x' a a' hk hk' hN hN' hl => ?_,
    fun k k' x x' a a' hk hk' hN hN' hl => ?_⟩
  · have hn := (hC x hx).mp hN
    have hbx := (h.letter x hx hn).1
    have hm := hB.letters _ hbx
    rw [← hsrc, List.mem_map] at hm
    obtain ⟨vb, hvb, he⟩ := hm
    obtain ⟨hvbA, hkeep⟩ := List.mem_filter.mp hvb
    have hvn : ¬ N' vb.1 := by simpa [keepP] using hkeep
    refine ⟨vb, hvbA, (hC _ (srcL _ hvbA)).mpr hvn, ?_⟩
    have h1 := hb x hx hn
    have h2 := hb vb.1 (srcL _ hvbA) hvn
    rw [he] at h2
    exact h1.trans' h2.symm'
  · have hn := (hC _ (srcL _ hvb)).mp hN
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
    have hp := place (by rw [hk]) hn
    rw [hsrc, hB.src_eq, ← htgt] at hp
    rw [List.getElem?_map] at hp
    cases h' : ((runTgt W A 0).filter (keepP N'))[(List.take k (runSrc W A 0)).countP (keepP N')]? with
    | none => rw [h'] at hp; cases hp
    | some vb' =>
      rw [h'] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      have hm := List.mem_of_getElem? h'
      obtain ⟨hvbA, hkeep⟩ := List.mem_filter.mp hm
      have hvn : ¬ N' vb'.1 := by simpa [keepP] using hkeep
      refine ⟨vb', hvbA, (hC _ (tgtL _ hvbA)).mpr hvn, ?_⟩
      have h1 := hb vb.1 (srcL _ hvb) hn
      have h2 := hb vb'.1 (tgtL _ hvbA) hvn
      rw [hp] at h2
      exact h1.trans' h2.symm'
  · have hn := (hC x (srcL _ (List.mem_of_getElem? hk))).mp hN
    have hn' := (hC x' (srcL _ (List.mem_of_getElem? hk'))).mp hN'
    have heq := hB.linked_eq (h.linkBack hl hn)
    have p1 := place hk hn
    have p2 := place hk' hn'
    rw [hsrc] at p1 p2
    rw [heq] at p1
    have hij := nodup_getElem?_inj_pair hB.nodup p1 p2
    exact countP_take_inj (keepP N') hk hk' (by simp [keepP, hn]) (by simp [keepP, hn']) hij
  · have hn := (hC x (tgtL _ (List.mem_of_getElem? hk))).mp hN
    have hn' := (hC x' (tgtL _ (List.mem_of_getElem? hk'))).mp hN'
    have heq := hB.linked_eq (h.linkBack hl hn)
    have p1 := place hk hn
    have p2 := place hk' hn'
    rw [htgt] at p1 p2
    rw [heq] at p1
    have hij := nodup_getElem?_inj_pair hB.tgt_nodup p1 p2
    exact countP_take_inj (keepP N') hk hk' (by simp [keepP, hn]) (by simp [keepP, hn']) hij

end Paths

section IdLikeExprs

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem idLike_idPorts (L : List (ℕ × Bool)) : IdLike (Cat.plusProgram ws) (Cat.idPorts ws L) := by
  cases L with
  | nil =>
    refine ⟨by simp [PlusCatalogue.idPorts, runSrc, runTgt], fun o x y φ h => h, fun x hx => ?_, ?_⟩
    · obtain ⟨e, he, -, h2⟩ := hx
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
      subst he
      simp [runSrc, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws] at h2
    · simp [PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | cons a l =>
    have hne : a :: l ≠ [] := List.cons_ne_nil _ _
    have hs := runSrc_idPorts_eq_tgt Cat ws _ 0 hne
    exact ⟨hs, idPorts_noJoins Cat ws _, fun x hx => by rw [hs]; exact idPorts_letter Cat ws _ hne x hx,
      by rw [hs]; exact idPorts_nodup Cat ws _ hne⟩

end IdLikeExprs

section Tensor

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem IdLike.tensor {f g : CExpr S} (hf : IdLike W f) (hg : IdLike W g) : IdLike W (.tensor f g) := by
  have es : runSrc W (.tensor f g) 0 = runSrc W f 0 ++ (runSrc W g 0).map (shiftLB (leafCount f)) := by
    show runSrc W f 0 ++ runSrc W g (0 + _) = _; rw [runSrc_zero_add]
  have et : runTgt W (.tensor f g) 0 = runTgt W f 0 ++ (runTgt W g 0).map (shiftLB (leafCount f)) := by
    show runTgt W f 0 ++ runTgt W g (0 + _) = _; rw [runTgt_zero_add]
  have ltf : ∀ y ∈ (runSrc W f 0).map Prod.fst, y.1 < leafCount f := fun y hy => by
    obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hy
    have := letterAt_range (runSrc_letter (ws := W) f 0 vb hvb); simpa using this.2
  refine ⟨by rw [es, et, hf.src_eq, hg.src_eq], fun o x y φ h => ?_, fun x hx => ?_, ?_⟩
  · rcases h with h | h
    · exact hf.noJoins _ x y φ h
    · exact hg.noJoins _ x y φ h
  · rw [es, List.map_append, List.mem_append]
    rcases (runLetter_tensor0 (W := W) f g x).mp hx with ⟨-, h⟩ | ⟨hl, h⟩
    · exact .inl (hf.letters x h)
    · right
      have := hg.letters _ h
      rw [List.map_map]
      obtain ⟨vb, hvb, hv⟩ := List.mem_map.mp this
      refine List.mem_map.mpr ⟨vb, hvb, ?_⟩
      simp only [Function.comp, shiftLB, shiftL, hv]
      ext
      · show x.1 - leafCount f + leafCount f = x.1; omega
      · rfl
  · rw [es, List.map_append, List.nodup_append]
    refine ⟨hf.nodup, ?_, ?_⟩
    · have e : ((runSrc W g 0).map (shiftLB (leafCount f))).map Prod.fst =
          ((runSrc W g 0).map Prod.fst).map (shiftL (leafCount f)) := by
        simp [List.map_map, Function.comp_def, shiftLB]
      rw [e]
      exact hg.nodup.map fun x y hxy => by
        simp only [shiftL, Prod.mk.injEq] at hxy
        exact Prod.ext (by omega) hxy.2
    · intro x hx y hy hxy
      subst hxy
      have h1 := ltf x hx
      rw [List.map_map] at hy
      obtain ⟨vb, -, hv⟩ := List.mem_map.mp hy
      simp only [Function.comp, shiftLB, shiftL] at hv
      have := congrArg Prod.fst hv
      simp only at this
      omega

/-- **All letters new against an expression without letters.** -/
theorem RunSim.toVoid (A : CExpr S) {B : CExpr S} (hs : runSrc W B 0 = []) (ht : runTgt W B 0 = [])
    (hj : ∀ o x y φ, ¬ RunJoins W B o x y φ) (c : ℕ × ℕ) :
    RunSim W A B (fun _ => c) (fun _ => True) (fun _ => False) := by
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ h => absurd trivial h, fun _ _ h => absurd trivial h,
    fun _ _ _ h => absurd trivial h, ⟨id, fun c d hcd _ => absurd hcd.choose_spec (hj 0 c d _), fun _ _ h =>
      absurd trivial h⟩, ?_, ?_⟩
  · rw [filt_true, hs]; rfl
  · rw [filt_true, ht]; rfl

end Tensor

end SymPlGH.Paper.Section14Record
