module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleLeaves
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# A local tensor with the markers on its legs is a tangle (Lemma 14.40, Lemma 14.22)

In the expansion with markers, a local tensor between the words `u` and `v` of letters of the datum carries the marker
of its leg on every leg (`PlusCatalogue.wrapOcc` with `PlusCatalogue.legTag`). The markers of a word stand at the
leaves `o, o + 1, …`, each reading its letter at its source and continuing it to its target
(`readsAt_legTag_facts`). A run of the local tensor joins the place `a` of its source to the marker of its leg `a`,
and the place `b` of its target to the marker of its leg `|u| + b` (`tangle_wrapOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Occ

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem portWordAt_legTag_length (a : Letter) (ha : a ∈ Cat.letters) :
    (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
  simp [portWordAt, Cat.word_leafAddr ws a ha, WordNode.dualWord]

theorem portWordAt_emptyAddr_length_t :
    (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 := by
  simp [portWordAt, Cat.word_emptyAddr ws]

/-- **The markers on the legs of a word**: their leaves, sources, targets, ends, joins and letters. -/
theorem readsAt_legTag_facts (i j : ℕ) : ∀ (u : Word) (off o : ℕ), (∀ a ∈ u, a ∈ Cat.letters) →
    leafCount (Cat.readsAt ws (Cat.legTag ws i j) off u) = u.length + 1 ∧
    runSrc (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i j) off u) o =
      (List.range u.length).map (fun a => ((o + a, 0), false)) ∧
    runTgt (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i j) off u) o =
      (List.range u.length).map (fun a => ((o + a, 1), false)) ∧
    endsAt (Cat.readsAt ws (Cat.legTag ws i j) off u) o = (List.range u.length).map (fun a => (o + a, 0)) ∧
    (∀ x y, JoinsAt (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i j) off u) o x y ↔
      ∃ a < u.length, x = (o + a, 1) ∧ y = (o + a, 0)) ∧
    (∀ x, LetterAt (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i j) off u) o x ↔
      ∃ a < u.length, x = (o + a, 0) ∨ x = (o + a, 1))
  | [], off, o, _ => by
    have hl := portWordAt_emptyAddr_length_t Cat ws
    refine ⟨rfl, ?_, ?_, rfl, fun x y => ?_, fun x => ?_⟩
    · show lettersAt o _ false = _; rw [hl]; rfl
    · show lettersAt o _ false = _; rw [hl]; rfl
    · simp only [List.length_nil, Nat.not_lt_zero, false_and, exists_false, iff_false]
      exact fun ⟨_, h⟩ => h
    · simp only [List.length_nil, Nat.not_lt_zero, false_and, exists_false, iff_false]
      rintro ⟨e, he, -, h⟩
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he
      subst he
      simp only [runSrc, runTgt, hl] at h
      simp [lettersAt] at h
  | a :: rest, off, o, hu => by
    have ha : a ∈ Cat.letters := hu a (List.mem_cons_self ..)
    have hl := portWordAt_legTag_length Cat ws a ha
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ :=
      readsAt_legTag_facts i j rest (off + 1) (o + 1) (fun b hb => hu b (List.mem_cons_of_mem _ hb))
    have hR : Cat.readsAt ws (Cat.legTag ws i j) off (a :: rest) =
        .tensor (Cat.legTag ws i j off a) (Cat.readsAt ws (Cat.legTag ws i j) (off + 1) rest) := rfl
    have hlc : leafCount (Cat.legTag ws i j off a) = 1 := rfl
    have hs1 : runSrc (Cat.plusProgram ws) (Cat.legTag ws i j off a) o = [((o, 0), false)] := by
      show lettersAt o _ false = _; rw [hl]; rfl
    have ht1 : runTgt (Cat.plusProgram ws) (Cat.legTag ws i j off a) o = [((o, 1), false)] := by
      show (List.range _).map _ = _; rw [hl]; simp [hl]
    have he1 : endsAt (Cat.legTag ws i j off a) o = [(o, 0)] := by
      simp [endsAt, leavesFrom, PlusCatalogue.legTag]
    have hj1 : ∀ x y, JoinsAt (Cat.plusProgram ws) (Cat.legTag ws i j off a) o x y ↔ x = (o, 1) ∧ y = (o, 0) := by
      intro x y
      constructor
      · rintro ⟨φ, jj, hjj, rfl, rfl, -⟩
        rw [hl] at hjj
        have : jj = 0 := by omega
        subst this
        simp [tableCont, hl]
      · rintro ⟨rfl, rfl⟩
        exact ⟨false, 0, by rw [hl]; omega, by rw [hl], by simp [tableCont], rfl⟩
    have hrange : ∀ (f : ℕ → (ℕ × ℕ) × Bool) (n : ℕ), (List.range (n + 1)).map f =
        f 0 :: (List.range n).map (fun a => f (a + 1)) := by
      intro f n; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [hR]
    refine ⟨?_, ?_, ?_, ?_, fun x y => ?_, fun x => ?_⟩
    · simp only [leafCount, hlc, ih1, List.length_cons]; omega
    · simp only [runSrc, hs1, hlc, ih2, List.length_cons, hrange, Nat.add_zero, List.singleton_append]
      congr 1; apply List.map_congr_left; intro b _; congr 2; omega
    · simp only [runTgt, ht1, hlc, ih3, List.length_cons, hrange, Nat.add_zero, List.singleton_append]
      congr 1; apply List.map_congr_left; intro b _; congr 2; omega
    · rw [endsAt_tensor, he1, hlc, ih4, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, List.singleton_append]
      congr 1; apply List.map_congr_left; intro b _; simp only [Function.comp_apply]; congr 1; omega
    · constructor
      · rintro ⟨φ, h | h⟩
        · obtain ⟨rfl, rfl⟩ := (hj1 x y).mp ⟨φ, h⟩
          exact ⟨0, by simp, rfl, rfl⟩
        · rw [hlc] at h
          obtain ⟨b, hb, rfl, rfl⟩ := (ih5 x y).mp ⟨φ, h⟩
          exact ⟨b + 1, by simp; omega, by congr 1; omega, by congr 1; omega⟩
      · rintro ⟨b, hb, rfl, rfl⟩
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h
          obtain ⟨φ, hj⟩ := (hj1 (o + 0, 1) (o + 0, 0)).mpr ⟨rfl, rfl⟩
          exact ⟨φ, Or.inl hj⟩
        · obtain ⟨φ, hj⟩ := (ih5 (o + b, 1) (o + b, 0)).mpr
            ⟨b - 1, by simp at hb; omega, by congr 1; omega, by congr 1; omega⟩
          exact ⟨φ, Or.inr (by rw [hlc]; exact hj)⟩
    · rw [letterAt_tensor, hlc, ih6]
      have hleaf : LetterAt (Cat.plusProgram ws) (Cat.legTag ws i j off a) o x ↔ x = (o, 0) ∨ x = (o, 1) := by
        rw [letterAt_leaf_iff (fun _ _ h => by cases h) (fun _ _ h => by cases h), hs1, ht1]
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        constructor
        · rintro ⟨-, h | h⟩ <;> [exact Or.inl h; exact Or.inr h]
        · rintro (rfl | rfl) <;> simp
      rw [hleaf]
      constructor
      · rintro ((rfl | rfl) | ⟨b, hb, h | h⟩)
        · exact ⟨0, by simp, Or.inl rfl⟩
        · exact ⟨0, by simp, Or.inr rfl⟩
        · exact ⟨b + 1, by simp; omega, Or.inl (by rw [h]; congr 1; omega)⟩
        · exact ⟨b + 1, by simp; omega, Or.inr (by rw [h]; congr 1; omega)⟩
      · rintro ⟨b, hb, h | h⟩
        · rcases Nat.eq_zero_or_pos b with hb0 | hb0
          · subst hb0; left; left; simpa using h
          · right; exact ⟨b - 1, by simp at hb; omega, Or.inl (by rw [h]; congr 1; omega)⟩
        · rcases Nat.eq_zero_or_pos b with hb0 | hb0
          · subst hb0; left; right; simpa using h
          · right; exact ⟨b - 1, by simp at hb; omega, Or.inr (by rw [h]; congr 1; omega)⟩

theorem range_map_get {α : Type} {f : ℕ → α} {n kk : ℕ} {z : α} (h : ((List.range n).map f)[kk]? = some z) :
    kk < n ∧ f kk = z := by
  rw [List.getElem?_map] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.getElem?_eq_some_iff] at hr
  obtain ⟨h1, h2⟩ := hr
  simp only [List.length_range, List.getElem_range] at h1 h2
  exact ⟨h1, by rw [h2]⟩

theorem range_get {n a : ℕ} (ha : a < n) : (List.range n)[a]? = some a := by
  rw [List.getElem?_eq_getElem (by simpa using ha), List.getElem_range]

/-- **The pairing of a local tensor with its markers**, its leaves numbered from `o`, with `nu` legs at its source
and `nv` at its target: the place `a` of its source with the marker of its leg `a`, the place `b` of its target with
the marker of its leg `nu + b`. -/
def wrapTPi (o nu : ℕ) : TPt → TPt
  | .s a => .e (o + a, 0)
  | .t b => .e (o + nu + 2 + b, 0)
  | .e x => if x.1 < o + nu + 1 then .s (x.1 - o) else .t (x.1 - (o + nu + 2))

/-- **A local tensor with the markers on its legs is a tangle.** -/
theorem tangle_wrapOcc (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) (hin : (P.R.signature.input k).length = u.length)
    (hout : (P.R.signature.output k).length = v.length) (o : ℕ) :
    Tangle (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o (wrapTPi o u.length) := by
  set W := Cat.plusProgram ws
  set nu := u.length
  set nv := v.length
  set oc := o + nu + 1
  set o2 := o + nu + 2
  set R1 := Cat.readsAt ws (Cat.legTag ws i j) 0 u
  set R2 := Cat.readsAt ws (Cat.legTag ws i j) nu v
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := readsAt_legTag_facts Cat ws i j u 0 o hu
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := readsAt_legTag_facts Cat ws i j v nu o2 hv
  have hwrap : Cat.wrapOcc ws (Cat.legTag ws i j) k u v = .comp R1 (.comp (.occ k) R2) := rfl
  have hoc : o + leafCount R1 = oc := by show o + leafCount R1 = o + nu + 1; rw [a1]; omega
  have ho2 : oc + leafCount (CExpr.occ (S := P.R.signature) k) = o2 := by simp only [leafCount]; omega
  have hsrc : runSrc W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o =
      (List.range nu).map (fun a => ((o + a, 0), false)) := by rw [hwrap]; exact a2
  have htgt : runTgt W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o =
      (List.range nv).map (fun b => ((o2 + b, 1), false)) := by
    rw [hwrap]; show runTgt W R2 (o + leafCount R1 + leafCount (CExpr.occ (S := P.R.signature) k)) = _
    rw [hoc, ho2]; exact b3
  have hends : endsAt (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o =
      (List.range nu).map (fun a => (o + a, 0)) ++ (List.range nv).map (fun b => (o2 + b, 0)) := by
    have e0 : endsAt (CExpr.occ (S := P.R.signature) k) oc = [] := rfl
    rw [hwrap, endsAt_comp, endsAt_comp, hoc, ho2, a4, b4, e0, List.nil_append]
  have hosrc : runSrc W (CExpr.occ (S := P.R.signature) k) oc = (List.range nu).map (fun a => ((oc, a), false)) := by
    show lettersAt oc _ false = _; rw [hin]; rfl
  have hotgt : runTgt W (CExpr.occ (S := P.R.signature) k) oc =
      (List.range nv).map (fun b => ((oc, nu + b), false)) := by
    show (List.range _).map _ = _; rw [hout, hin]
  -- the joins
  have hjoins : ∀ x y, JoinsAt W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o x y →
      (∃ a < nu, x = (o + a, 1) ∧ y = (o + a, 0)) ∨ (∃ b < nv, x = (o2 + b, 1) ∧ y = (o2 + b, 0)) ∨
      (∃ a < nu, x = (o + a, 1) ∧ y = (oc, a)) ∨ (∃ b < nv, x = (oc, nu + b) ∧ y = (o2 + b, 0)) := by
    intro x y ⟨φ, h⟩
    rw [hwrap] at h
    rcases h with h | h | ⟨kk, aa, bb, hx, hy, -⟩
    · exact Or.inl ((a5 x y).mp ⟨φ, h⟩)
    · rw [hoc] at h
      rcases h with h | h | ⟨kk, aa, bb, hx, hy, -⟩
      · exact h.elim
      · rw [ho2] at h; exact Or.inr (Or.inl ((b5 x y).mp ⟨φ, h⟩))
      · rw [hotgt] at hx; rw [ho2, b2] at hy
        obtain ⟨hk, hx'⟩ := range_map_get hx
        obtain ⟨-, hy'⟩ := range_map_get hy
        simp only [Prod.mk.injEq] at hx' hy'
        exact Or.inr (Or.inr (Or.inr ⟨kk, hk, hx'.1.symm, hy'.1.symm⟩))
    · rw [a3] at hx; rw [hoc] at hy
      change (runSrc W (CExpr.occ (S := P.R.signature) k) oc)[kk]? = _ at hy
      rw [hosrc] at hy
      obtain ⟨hk, hx'⟩ := range_map_get hx
      obtain ⟨-, hy'⟩ := range_map_get hy
      simp only [Prod.mk.injEq] at hx' hy'
      exact Or.inr (Or.inr (Or.inl ⟨kk, hk, hx'.1.symm, hy'.1.symm⟩))
  -- the links
  have l1 : ∀ a < nu, LinkedAt W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o (o + a, 1) (o + a, 0) := by
    intro a ha; rw [hwrap]
    exact LinkedAt.comp_left (Relation.EqvGen.rel _ _ ((a5 _ _).mpr ⟨a, ha, rfl, rfl⟩))
  have l2 : ∀ b < nv, LinkedAt W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o (o2 + b, 1) (o2 + b, 0) := by
    intro b hb; rw [hwrap]
    have h0 : LinkedAt W R2 o2 (o2 + b, 1) (o2 + b, 0) := Relation.EqvGen.rel _ _ ((b5 _ _).mpr ⟨b, hb, rfl, rfl⟩)
    have h1 : LinkedAt W (.comp (.occ k) R2) oc (o2 + b, 1) (o2 + b, 0) :=
      LinkedAt.comp_right (show LinkedAt W R2 (oc + leafCount (CExpr.occ (S := P.R.signature) k)) _ _ by
        rw [ho2]; exact h0)
    exact LinkedAt.comp_right (show LinkedAt W _ (o + leafCount R1) _ _ by rw [hoc]; exact h1)
  have l3 : ∀ a < nu, LinkedAt W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o (o + a, 1) (oc, a) := by
    intro a ha; rw [hwrap]
    refine linkedAt_zip (k := a) (a := false) (b := false) ?_ ?_
    · rw [a3, List.getElem?_map, range_get ha]; rfl
    · rw [hoc]; change (runSrc W (CExpr.occ (S := P.R.signature) k) oc)[a]? = _
      rw [hosrc, List.getElem?_map, range_get ha]; rfl
  have l4 : ∀ b < nv, LinkedAt W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o (oc, nu + b) (o2 + b, 0) := by
    intro b hb; rw [hwrap]
    have h1 : LinkedAt W (.comp (.occ k) R2) oc (oc, nu + b) (o2 + b, 0) := by
      refine linkedAt_zip (k := b) (a := false) (b := false) ?_ ?_
      · rw [hotgt, List.getElem?_map, range_get hb]; rfl
      · rw [ho2, b2, List.getElem?_map, range_get hb]; rfl
    exact LinkedAt.comp_right (show LinkedAt W _ (o + leafCount R1) _ _ by rw [hoc]; exact h1)
  -- the boundary points
  have hvalid : ∀ b : TPt, b.Valid W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o ↔
      (∃ a < nu, b = .s a ∨ b = .e (o + a, 0)) ∨ (∃ c < nv, b = .t c ∨ b = .e (o2 + c, 0)) := by
    intro b
    cases b with
    | e x =>
      simp only [TPt.Valid, hends, List.mem_append, List.mem_map, List.mem_range, reduceCtorEq, false_or,
        TPt.e.injEq]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨c, hc, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨c, hc, rfl⟩
    | s a =>
      simp only [TPt.Valid, hsrc, List.length_map, List.length_range, reduceCtorEq, or_false, TPt.s.injEq,
        false_or]
      constructor
      · intro h; exact Or.inl ⟨a, h, rfl⟩
      · rintro (⟨a', ha', rfl⟩ | ⟨c, -, h⟩)
        · exact ha'
        · exact h.elim
    | t c =>
      simp only [TPt.Valid, htgt, List.length_map, List.length_range, reduceCtorEq, or_false, TPt.t.injEq,
        false_or]
      constructor
      · intro h; exact Or.inr ⟨c, h, rfl⟩
      · rintro (⟨a, -, h⟩ | ⟨c', hc', rfl⟩)
        · exact h.elim
        · exact hc'
  have hls : ∀ a < nu, (TPt.s a).letter W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o = (o + a, 0) := by
    intro a ha; simp [TPt.letter, srcLs, hsrc, List.getD_eq_getElem?_getD, ha]
  have hlt : ∀ c < nv, (TPt.t c).letter W (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o = (o2 + c, 1) := by
    intro c hc; simp [TPt.letter, tgtL, htgt, List.getD_eq_getElem?_getD, hc]
  have pe1 : ∀ a < nu, wrapTPi o nu (.e (o + a, 0)) = .s a := by
    intro a ha; simp only [wrapTPi]; rw [if_pos (by omega)]; congr 1; omega
  have pe2 : ∀ c < nv, wrapTPi o nu (.e (o2 + c, 0)) = .t c := by
    intro c hc; simp only [wrapTPi]; rw [if_neg (by omega)]; congr 1; omega
  have ps : ∀ a, wrapTPi o nu (.s a) = .e (o + a, 0) := fun a => rfl
  have pt : ∀ c, wrapTPi o nu (.t c) = .e (o2 + c, 0) := fun c => rfl
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
  · rcases (hvalid b).mp hb with ⟨a, ha, rfl | rfl⟩ | ⟨c, hc, rfl | rfl⟩
    · rw [ps]; exact (hvalid _).mpr (Or.inl ⟨a, ha, Or.inr rfl⟩)
    · rw [pe1 a ha]; exact (hvalid _).mpr (Or.inl ⟨a, ha, Or.inl rfl⟩)
    · rw [pt]; exact (hvalid _).mpr (Or.inr ⟨c, hc, Or.inr rfl⟩)
    · rw [pe2 c hc]; exact (hvalid _).mpr (Or.inr ⟨c, hc, Or.inl rfl⟩)
  · rcases (hvalid b).mp hb with ⟨a, ha, rfl | rfl⟩ | ⟨c, hc, rfl | rfl⟩
    · rw [ps, pe1 a ha]
    · rw [pe1 a ha, ps]
    · rw [pt, pe2 c hc]
    · rw [pe2 c hc, pt]
  · rcases (hvalid b).mp hb with ⟨a, ha, rfl | rfl⟩ | ⟨c, hc, rfl | rfl⟩
    · rw [ps]; simp
    · rw [pe1 a ha]; simp
    · rw [pt]; simp
    · rw [pe2 c hc]; simp
  · rcases (hvalid b).mp hb with ⟨a, ha, rfl | rfl⟩ | ⟨c, hc, rfl | rfl⟩
    · rw [ps, hls a ha]; exact Relation.EqvGen.refl _
    · rw [pe1 a ha, hls a ha]; exact Relation.EqvGen.refl _
    · rw [pt, hlt c hc]; exact l2 c hc
    · rw [pe2 c hc, hlt c hc]; exact (l2 c hc).symm'
  · rw [hwrap, letterAt_comp, letterAt_comp, hoc, ho2, a6, b6] at hx
    rcases hx with ⟨a, ha, rfl | rfl⟩ | hx | ⟨c, hc, rfl | rfl⟩
    · exact ⟨.s a, (hvalid _).mpr (Or.inl ⟨a, ha, Or.inl rfl⟩), by rw [hls a ha]; exact Relation.EqvGen.refl _⟩
    · exact ⟨.s a, (hvalid _).mpr (Or.inl ⟨a, ha, Or.inl rfl⟩), by rw [hls a ha]; exact l1 a ha⟩
    · obtain ⟨h1, h2⟩ := (letterAt_leaf_iff (fun _ _ h => by cases h) (fun _ _ h => by cases h)).mp hx
      rw [hosrc, hotgt] at h2
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at h2
      rcases h2 with ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩
      · exact ⟨.s a, (hvalid _).mpr (Or.inl ⟨a, ha, Or.inl rfl⟩), by
          rw [hls a ha]; exact (l3 a ha).symm'.trans' (l1 a ha)⟩
      · exact ⟨.t c, (hvalid _).mpr (Or.inr ⟨c, hc, Or.inl rfl⟩), by
          rw [hlt c hc]; exact (l4 c hc).trans' (l2 c hc).symm'⟩
    · exact ⟨.t c, (hvalid _).mpr (Or.inr ⟨c, hc, Or.inl rfl⟩), by rw [hlt c hc]; exact (l2 c hc).symm'⟩
    · exact ⟨.t c, (hvalid _).mpr (Or.inr ⟨c, hc, Or.inl rfl⟩), by rw [hlt c hc]; exact Relation.EqvGen.refl _⟩
  · set π := wrapTPi o nu
    refine ⟨fun x => if x.1 < oc then tanglePair π (.s (x.1 - o))
      else if x.1 = oc then (if x.2 < nu then tanglePair π (.s x.2) else tanglePair π (.t (x.2 - nu)))
      else tanglePair π (.t (x.1 - o2)), fun x y hxy => ?_, fun b hb => ?_⟩
    · rcases hjoins x y hxy with ⟨a, ha, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩
      · dsimp only; rw [if_pos (by omega), if_pos (by omega)]
      · dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · dsimp only
        rw [if_pos (by omega), if_neg (by omega), if_pos rfl, if_pos ha, show o + a - o = a by omega]
      · dsimp only
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show nu + c - nu = c by omega, show o2 + c - o2 = c by omega]
    · have swap : ∀ B B' : TPt, π B = B' → π B' = B → tanglePair π B = tanglePair π B' := by
        intro B B' h1 h2; funext X; simp only [tanglePair, h1, h2, eq_iff_iff]; tauto
      rcases (hvalid b).mp hb with ⟨a, ha, rfl | rfl⟩ | ⟨c, hc, rfl | rfl⟩
      · rw [hls a ha]; dsimp only; rw [if_pos (by omega), show o + a - o = a by omega]
      · simp only [TPt.letter, show o + a < oc from by omega, ↓reduceIte, show o + a - o = a from by omega]
        exact swap _ _ (ps a) (pe1 a ha)
      · rw [hlt c hc]; dsimp only; rw [if_neg (by omega), if_neg (by omega), show o2 + c - o2 = c by omega]
      · simp only [TPt.letter, show ¬ o2 + c < oc from by omega, show ¬ o2 + c = oc from by omega, ↓reduceIte,
          show o2 + c - o2 = c from by omega]
        exact swap _ _ (pt c) (pe2 c hc)

end Occ

end SymPlGH.Paper.Section14Record
