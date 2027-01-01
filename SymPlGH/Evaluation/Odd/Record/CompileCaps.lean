module

public import SymPlGH.Evaluation.Odd.Record.CompileWalk
public import SymPlGH.Evaluation.Odd.Record.SumFormKernel

/-!
# The caps of the off-tree edges

Lemma 15.23 (outside the perimeter the arcs form a noncrossing matching
closed by the ordered caps), Theorem 15.20 (innermost pairs are removed in linear order).

A word of legs in which every off-tree edge of a list occurs once at each of its two ends
(`CapWord`) is closed by the cap order: after the edge maps of the left shore every leg carries a kernel to the
colour of its vertex (`legKernel`), and each genuine cap removes the two legs of its edge, which are adjacent, and
multiplies the weight by the pairing of their kernels, `q^{-1/2} H` at the colours of the two ends
(`capEval_sumFormK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed) [NeZero q] (x : FieldedInput Pr)

/-- A word of legs holding each listed edge once at each end. -/
structure CapWord (word : List (ℕ × VertexCode)) (offs : List ℕ) : Prop where
  perm : word.Perm (offs.flatMap (edgeLegs x.graph.val))
  nodup : offs.Nodup

omit [NeZero q] in
/-- The inserted value depends only on the values of the inserted function. -/
theorem insertValue_congr {p u v : ℕ} (G : List (Fin q) → List (Fin q) → L.K)
    {F F' : List (Fin q) → L.K} {n : ℕ} (h : ∀ cs : List (Fin q), cs.length = n → F cs = F' cs)
    (cs : List (Fin q)) (hcs : cs.length + u = n + v) (hp : p + v ≤ cs.length) :
    insertValue p u v G F cs = insertValue p u v G F' cs := by
  unfold insertValue
  apply Finset.sum_congr rfl
  intro f _
  rw [h]
  simp
  omega

omit [NeZero q] in
/-- The list `X ++ [a, b] ++ Z` has `a` at position `|X|` and `b` at `|X| + 1`. -/
theorem get_mid {α : Type} (X Z : List α) (a b : α) :
    (X ++ [a, b] ++ Z)[X.length]? = some a ∧ (X ++ [a, b] ++ Z)[X.length + 1]? = some b := by
  constructor <;> simp [List.append_assoc]

omit [NeZero q] in
/-- A cap step splits the word around the cap. -/
theorem capStep_split {word word' : List (ℕ × VertexCode)} {e : ℕ}
    (h : capStep word e = some word') :
    ∃ i y₁ y₂, word = word.take i ++ [y₁, y₂] ++ word.drop (i + 2) ∧ y₁.1 = e ∧ y₂.1 = e ∧
      word' = word.take i ++ word.drop (i + 2) ∧ i = word.findIdx (fun y => y.1 = e) ∧
      i + 2 ≤ word.length := by
  unfold capStep at h
  simp only at h
  split at h
  · next y hy =>
    split_ifs at h with hc
    cases h
    set i := word.findIdx (fun y => decide (y.1 = e)) with hidef
    have hi : i < word.length := hc.2
    obtain ⟨hi1, hyi⟩ := List.getElem?_eq_some_iff.mp hy
    have hp : decide ((word[i]'hi).1 = e) = true := List.findIdx_getElem (w := hi)
    refine ⟨i, word[i]'hi, y, ?_, by simpa using hp, hc.1, ?_, rfl, by omega⟩
    · conv_lhs => rw [← List.take_append_drop i word]
      rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hi1, hyi]
      simp
    · have hX : (word.take i).length = i := by simp; omega
      rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.take_left' hX,
        List.drop_append, List.drop_eq_nil_of_le (by rw [hX]; omega : (word.take i).length ≤ i + 1),
        hX]
      simp [List.drop_drop]
  · cases h

omit [NeZero q] in
/-- A leg of an edge lies on the edge and at one of its ends. -/
theorem mem_edgeLegs {e : ℕ} {y : ℕ × VertexCode} (h : y ∈ edgeLegs x.graph.val e) :
    y.1 = e ∧ ∃ a b, x.graph.val.edges[e]? = some (a, b) ∧
      (y = (e, (false, a)) ∨ y = (e, (true, b))) := by
  unfold edgeLegs at h
  split at h
  · next a b hab =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨rfl, a, b, hab, Or.inl rfl⟩
    · exact ⟨rfl, a, b, hab, Or.inr rfl⟩
  · simp at h

omit [NeZero q] in
/-- The legs of distinct edges are distinct. -/
theorem nodup_flatMap_edgeLegs {offs : List ℕ} (h : offs.Nodup) :
    (offs.flatMap (edgeLegs x.graph.val)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => ?_, ?_⟩
  · unfold edgeLegs
    split <;> simp
  · refine h.imp fun {e e'} hne => ?_
    intro y hy hy'
    exact hne ((mem_edgeLegs x hy).1.symm.trans (mem_edgeLegs x hy').1)

omit [NeZero q] in
/-- A cap word splits around a cap. -/
theorem capWord_split {word : List (ℕ × VertexCode)} {offs : List ℕ}
    (hw : CapWord x word offs) {X Y : List (ℕ × VertexCode)} {y₁ y₂ : ℕ × VertexCode} {e : ℕ}
    (hsplit : word = X ++ [y₁, y₂] ++ Y) (h₁ : y₁.1 = e) (h₂ : y₂.1 = e) :
    ∃ a b, x.graph.val.edges[e]? = some (a, b) ∧
      ((y₁ = (e, (false, a)) ∧ y₂ = (e, (true, b))) ∨
        (y₁ = (e, (true, b)) ∧ y₂ = (e, (false, a)))) ∧
      CapWord x (X ++ Y) (offs.erase e) ∧ e ∈ offs := by
  have hmem : ∀ y ∈ word, y.1 = e → e ∈ offs ∧ y ∈ edgeLegs x.graph.val e := by
    intro y hy hye
    obtain ⟨e', he', hy'⟩ := List.mem_flatMap.mp (hw.perm.subset hy)
    have := (mem_edgeLegs x hy').1
    subst hye
    rw [← this] at he' hy'
    exact ⟨he', hy'⟩
  have hy₁ : y₁ ∈ word := by rw [hsplit]; simp
  have hy₂ : y₂ ∈ word := by rw [hsplit]; simp
  obtain ⟨he, hl₁⟩ := hmem y₁ hy₁ h₁
  obtain ⟨-, hl₂⟩ := hmem y₂ hy₂ h₂
  have hnd : word.Nodup := hw.perm.nodup_iff.mpr (nodup_flatMap_edgeLegs x hw.nodup)
  have hne : y₁ ≠ y₂ := by
    intro h
    rw [hsplit] at hnd
    simp [h, List.nodup_append] at hnd
  obtain ⟨-, a, b, hab, hy₁'⟩ := mem_edgeLegs x hl₁
  obtain ⟨-, a', b', hab', hy₂'⟩ := mem_edgeLegs x hl₂
  rw [hab] at hab'
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using hab'
  have hlegs : edgeLegs x.graph.val e = [(e, (false, a)), (e, (true, b))] := by
    unfold edgeLegs
    rw [hab]
  have hpair : (y₁ = (e, (false, a)) ∧ y₂ = (e, (true, b))) ∨
      (y₁ = (e, (true, b)) ∧ y₂ = (e, (false, a))) := by
    rcases hy₁' with h1 | h1 <;> rcases hy₂' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  refine ⟨a, b, hab, hpair, ⟨?_, hw.nodup.erase e⟩, he⟩
  have h1 : word.Perm ([y₁, y₂] ++ (X ++ Y)) := by
    rw [hsplit]
    simp only [List.append_assoc]
    exact List.perm_append_comm.trans (by simp [List.perm_append_comm])
  have h2 : (offs.flatMap (edgeLegs x.graph.val)).Perm
      (edgeLegs x.graph.val e ++ (offs.erase e).flatMap (edgeLegs x.graph.val)) := by
    have := (List.perm_cons_erase he).flatMap_right (edgeLegs x.graph.val)
    simpa using this
  have h3 : ([y₁, y₂] : List (ℕ × VertexCode)).Perm (edgeLegs x.graph.val e) := by
    rw [hlegs]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _
  have h4 := (h1.symm.trans hw.perm).trans h2
  exact (List.perm_append_left_iff _).mp (h4.trans (h3.symm.append_right _))

/-- The kernel of an off-tree leg after the edge maps of the left shore: `q^{-1/2} H` from the colour of the vertex
on the left shore, the colour indicator on the right shore. -/
def legKernel : Bool → Fin q → Fin q → L.K
  | false => fun z v => T.invRoot * embed (blockAt Pr false v z)
  | true => deltaK

omit [NeZero q] in
/-- The kernels of the two legs of an off-tree edge pair to its value `q^{-1/2} H`. -/
theorem pair_legKernel (s : Bool) (a b : Fin q) :
    T.invRoot * embed (blockAt Pr s a b) = ∑ f, T.legKernel s f a * T.legKernel (!s) f b := by
  cases s
  · simp [legKernel, deltaK, mul_ite, Finset.sum_ite_eq']
  · simp [legKernel, deltaK, ite_mul, blockAt]

/-- **The caps in the cap order** on a sum over colourings of the vertices with the kernels of the legs. -/
theorem capEval_sumFormK (E : List VertexCode) : ∀ (caps : List ℕ) (word : List (ℕ × VertexCode))
    (offs : List ℕ) (W : (Fin E.length → Fin q) → L.K) (F : List (Fin q) → L.K),
    CapWord x word offs → capRun word caps = some [] → (∀ y ∈ word, y.2 ∈ E) →
    (∀ cs : List (Fin q), cs.length = word.length →
      F cs = sumFormK (word.map fun y => (E.idxOf y.2, T.legKernel y.2.1)) W cs) →
    capEval (word.map fun y => legLabel N y.2.1) (capPositions word caps) F =
      ∑ c, (caps.map (T.edgeVal x (kappa E c))).prod * W c
  | [], word, offs, W, F, _, hrun, _, hF => by
    simp only [capRun, Option.some.injEq] at hrun
    subst hrun
    simp only [capPositions, List.map_nil, capEval, List.prod_nil, one_mul]
    rw [hF [] rfl]
    simp [sumFormK, kmatch]
  | e :: rest, word, offs, W, F, hw, hrun, hE, hF => by
    simp only [capRun] at hrun
    cases hs : capStep word e with
    | none => rw [hs] at hrun; cases hrun
    | some word' =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨i, y₁, y₂, hsplit, h₁, h₂, hword', hi, hi2⟩ := capStep_split hs
      obtain ⟨a, b, hab, hpair, hw', -⟩ := capWord_split x hw hsplit h₁ h₂
      have hlen : word.length = i + 2 + (word.drop (i + 2)).length := by
        simp
        omega
      have hti : (word.take i).length = i := by simp; omega
      set bs := word.map fun y => legLabel N y.2.1 with hbs
      have hmid := get_mid (word.take i) (word.drop (i + 2)) y₁ y₂
      rw [← hsplit, hti] at hmid
      have hbsi : bs[i]? = some (legLabel N y₁.2.1) := by
        rw [hbs, List.getElem?_map, hmid.1]
        rfl
      have hbsi1 : bs[i + 1]? = some (legLabel N y₂.2.1) := by
        rw [hbs, List.getElem?_map, hmid.2]
        rfl
      have hside : y₂.2.1 = !y₁.2.1 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hshore : shoreAt bs i = y₁.2.1 := by
        simp [shoreAt, hbsi, legLabel]
      have hcond : CapAt bs i := by
        unfold CapAt
        rw [hshore, hbsi, hbsi1, hside]
        exact ⟨rfl, rfl⟩
      have hpos : capPositions word (e :: rest) = i :: capPositions word' rest := by
        simp only [capPositions, hs, hi]
      rw [hpos]
      simp only [capEval]
      rw [ite_of_pos hcond]
      have hbs' : bs.take i ++ bs.drop (i + 2) = word'.map fun y => legLabel N y.2.1 := by
        rw [hword', hbs, List.map_append, List.map_take, List.map_drop]
      rw [hbs']
      have hE' : ∀ y ∈ word', y.2 ∈ E := by
        intro y hy
        apply hE
        rw [hword'] at hy
        rw [hsplit]
        simp only [List.mem_append] at hy ⊢
        rcases hy with hy | hy
        · exact Or.inl (Or.inl hy)
        · exact Or.inr hy
      have ih := capEval_sumFormK E rest word' (offs.erase e)
        (fun c => T.edgeVal x (kappa E c) e * W c)
        (insertValue i 2 0 (gDelta (L := L) q) F) (by rw [hword']; exact hw') hrun hE' ?_
      · rw [ih]
        apply Finset.sum_congr rfl
        intro c _
        simp only [List.map_cons, List.prod_cons]
        ring
      · intro cs hcs
        have hcs' : cs.length = i + 0 + (word.drop (i + 2)).length := by
          rw [hcs, hword']
          simp
          omega
        rw [insertValue_congr (gDelta (L := L) q) hF cs (by rw [hcs']; omega) (by rw [hcs']; omega)]
        have hl : (word.map fun y => (E.idxOf y.2, T.legKernel y.2.1)) =
            (word.take i).map (fun y => (E.idxOf y.2, T.legKernel y.2.1)) ++
              [(E.idxOf y₁.2, T.legKernel y₁.2.1), (E.idxOf y₂.2, T.legKernel y₂.2.1)] ++
              (word.drop (i + 2)).map (fun y => (E.idxOf y.2, T.legKernel y.2.1)) := by
          conv_lhs => rw [hsplit]
          simp
        rw [hl, insertValue_capK i _ _ (by simp; omega) (E.idxOf y₁.2) (E.idxOf y₂.2) _ _ (gDelta (L := L) q)
          (fun x y => rfl) (fun x y => T.invRoot * embed (blockAt Pr y₁.2.1 x y))
          (fun a' b' => by rw [hside]; exact T.pair_legKernel y₁.2.1 a' b') W cs (by simpa using hcs')]
        rw [hword']
        simp only [List.map_append]
        unfold sumFormK
        refine Finset.sum_congr rfl fun c _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [edgeVal, hab, blockAt, kappa]
        · simp [edgeVal, hab, blockAt, kappa]

omit [NeZero q] in
/-- **The cap order closes the word**: on a word holding each listed edge once at each end
whose cap order empties it, the cap system exists. -/
theorem capSys_isSome : ∀ (caps : List ℕ) (word : List (ℕ × VertexCode)) (offs : List ℕ),
    CapWord x word offs → capRun word caps = some [] →
    (T.capSys (word.map fun y => legLabel N y.2.1) (capPositions word caps)).isSome
  | [], word, offs, _, hrun => by
    simp only [capRun, Option.some.injEq] at hrun
    subst hrun
    simp [capPositions, capSys]
  | e :: rest, word, offs, hw, hrun => by
    simp only [capRun] at hrun
    cases hs : capStep word e with
    | none => rw [hs] at hrun; cases hrun
    | some word' =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨i, y₁, y₂, hsplit, h₁, h₂, hword', hi, hi2⟩ := capStep_split hs
      obtain ⟨a, b, hab, hpair, hw', -⟩ := capWord_split x hw hsplit h₁ h₂
      have hti : (word.take i).length = i := by simp; omega
      set bs := word.map fun y => legLabel N y.2.1 with hbs
      have hmid := get_mid (word.take i) (word.drop (i + 2)) y₁ y₂
      rw [← hsplit, hti] at hmid
      have hbsi : bs[i]? = some (legLabel N y₁.2.1) := by
        rw [hbs, List.getElem?_map, hmid.1]
        rfl
      have hbsi1 : bs[i + 1]? = some (legLabel N y₂.2.1) := by
        rw [hbs, List.getElem?_map, hmid.2]
        rfl
      have hside : y₂.2.1 = !y₁.2.1 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hshore : shoreAt bs i = y₁.2.1 := by
        simp [shoreAt, hbsi, legLabel]
      have hcond : CapAt bs i := by
        unfold CapAt
        rw [hshore, hbsi, hbsi1, hside]
        exact ⟨rfl, rfl⟩
      have hpos : capPositions word (e :: rest) = i :: capPositions word' rest := by
        simp only [capPositions, hs, hi]
      have hbs' : bs.take i ++ bs.drop (i + 2) = word'.map fun y => legLabel N y.2.1 := by
        rw [hword', hbs, List.map_append, List.map_take, List.map_drop]
      rw [hpos]
      unfold capSys
      rw [dite_of_pos hcond, Option.isSome_map]
      have ih := capSys_isSome rest word' (offs.erase e) (by rw [hword']; exact hw') hrun
      rw [← hbs'] at ih
      exact ih

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
