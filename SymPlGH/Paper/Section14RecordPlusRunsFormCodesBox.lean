module

public import SymPlGH.Paper.Section14RecordPlusRunsFormBaseVector
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes

/-!
# The codes of the markers of a detached tree (Lemma 14.22, Lemma 14.39)

The markers of the expansion of a detached tree at the node `i` carry codes of legs of local tensors of `i`, and the
expansion numbers its local tensors one after the other (the inclusion `0`, the equality tensor of one leg `1`, the
tree from `2` on, the equality tensor of two legs last): so its codes are distinct (`codes_detached`). A local tensor
with its markers carries the codes of its legs (`legCodesIn_wrapOcc`); the crossings, identities, cups and caps carry
none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The codes of an expression are distinct codes of legs of the local tensors `lo, …, hi - 1` of the node `i`.** -/
def LegCodesIn (i lo hi : ℕ) (c : CExpr P.R.signature) : Prop :=
  (codesAt c 0).Nodup ∧ ∀ x ∈ codesAt c 0, ∃ j o, lo ≤ j ∧ j < hi ∧ x = legCode i j o

namespace LegCodesIn

variable {i : ℕ}

theorem of_nil {lo hi : ℕ} {c : CExpr P.R.signature} (h : codesAt c 0 = []) : LegCodesIn i lo hi c := by
  refine ⟨by rw [h]; exact List.nodup_nil, fun x hx => ?_⟩
  rw [h] at hx; cases hx

theorem mono {lo hi lo' hi' : ℕ} {c : CExpr P.R.signature} (h : LegCodesIn i lo hi c) (h₁ : lo' ≤ lo)
    (h₂ : hi ≤ hi') : LegCodesIn i lo' hi' c := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨j, o, hj₁, hj₂, rfl⟩ := h.2 x hx
  exact ⟨j, o, by omega, by omega, rfl⟩

theorem append {a b c d lo hi : ℕ} {f g : CExpr P.R.signature} (h₁ : LegCodesIn i a b f) (h₂ : LegCodesIn i c d g)
    (hdis : b ≤ c ∨ d ≤ a) (hl : lo ≤ a ∧ lo ≤ c) (hh : b ≤ hi ∧ d ≤ hi) :
    (codesAt f 0 ++ codesAt g 0).Nodup ∧
      ∀ x ∈ codesAt f 0 ++ codesAt g 0, ∃ j o, lo ≤ j ∧ j < hi ∧ x = legCode i j o := by
  refine ⟨List.nodup_append.mpr ⟨h₁.1, h₂.1, fun x hx y hy hxy => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨j, o, hj₁, hj₂, rfl⟩ := h₁.2 x hx
    obtain ⟨j', o', hj₁', hj₂', rfl⟩ := h₂.2 y hy
    have := (legCode_inj hxy).2.1
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j, o, hj₁, hj₂, rfl⟩ := h₁.2 x hx; exact ⟨j, o, by omega, by omega, rfl⟩
    · obtain ⟨j, o, hj₁, hj₂, rfl⟩ := h₂.2 x hx; exact ⟨j, o, by omega, by omega, rfl⟩

theorem comp {a b c d lo hi : ℕ} {f g : CExpr P.R.signature} (h₁ : LegCodesIn i a b f) (h₂ : LegCodesIn i c d g)
    (hdis : b ≤ c ∨ d ≤ a) (hl : lo ≤ a ∧ lo ≤ c) (hh : b ≤ hi ∧ d ≤ hi) : LegCodesIn i lo hi (.comp f g) := by
  unfold LegCodesIn; rw [codesAt_comp]; exact append h₁ h₂ hdis hl hh

theorem tensor {a b c d lo hi : ℕ} {f g : CExpr P.R.signature} (h₁ : LegCodesIn i a b f) (h₂ : LegCodesIn i c d g)
    (hdis : b ≤ c ∨ d ≤ a) (hl : lo ≤ a ∧ lo ≤ c) (hh : b ≤ hi ∧ d ≤ hi) : LegCodesIn i lo hi (.tensor f g) := by
  unfold LegCodesIn; rw [codesAt_tensor]; exact append h₁ h₂ hdis hl hh

/-- Two pieces of no codes around a middle. -/
theorem comp_nil_left {lo hi : ℕ} {f g : CExpr P.R.signature} (hf : codesAt f 0 = []) (h : LegCodesIn i lo hi g) :
    LegCodesIn i lo hi (.comp f g) := by
  unfold LegCodesIn; rw [codesAt_comp, hf, List.nil_append]; exact h

theorem comp_nil_right {lo hi : ℕ} {f g : CExpr P.R.signature} (h : LegCodesIn i lo hi f) (hg : codesAt g 0 = []) :
    LegCodesIn i lo hi (.comp f g) := by
  unfold LegCodesIn; rw [codesAt_comp, hg, List.append_nil]; exact h

theorem tensor_nil_left {lo hi : ℕ} {f g : CExpr P.R.signature} (hf : codesAt f 0 = []) (h : LegCodesIn i lo hi g) :
    LegCodesIn i lo hi (.tensor f g) := by
  unfold LegCodesIn; rw [codesAt_tensor, hf, List.nil_append]; exact h

theorem tensor_nil_right {lo hi : ℕ} {f g : CExpr P.R.signature} (h : LegCodesIn i lo hi f) (hg : codesAt g 0 = []) :
    LegCodesIn i lo hi (.tensor f g) := by
  unfold LegCodesIn; rw [codesAt_tensor, hg, List.append_nil]; exact h

end LegCodesIn

theorem codesAt_readsAt_legTag (ws : WordProgram) (i j : ℕ) : ∀ (off : ℕ) (v : Word) (o : ℕ),
    codesAt (Cat.readsAt ws (Cat.legTag ws i j) off v) o = (List.range v.length).map fun m => legCode i j (off + m)
  | off, [], o => codesAt_identity _ _
  | off, a :: v, o => by
    simp only [PlusCatalogue.readsAt]
    rw [codesAt_tensor, codesAt_readsAt_legTag ws i j (off + 1) v 0]
    simp only [codesAt, leavesFrom, PlusCatalogue.legTag, List.filterMap_cons, mcode, Bool.and_self, beq_self_eq_true,
      if_true, List.filterMap_nil, List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
      List.map_map, List.singleton_append]
    congr 1
    apply List.map_congr_left
    intro m _
    simp [Nat.add_assoc, Nat.add_comm 1 m]

/-- **A local tensor with its markers carries the codes of its legs.** -/
theorem legCodesIn_wrapOcc (ws : WordProgram) (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) :
    LegCodesIn i j (j + 1) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) := by
  have e : codesAt (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) 0 =
      (List.range u.length).map (fun m => legCode i j (0 + m)) ++
        (List.range v.length).map (fun m => legCode i j (u.length + m)) := by
    simp only [PlusCatalogue.wrapOcc]
    rw [codesAt_comp, codesAt_readsAt_legTag, codesAt_comp, codesAt_occ, codesAt_readsAt_legTag, List.nil_append]
  unfold LegCodesIn
  rw [e]
  refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact List.Nodup.map (fun a b h => by have := (legCode_inj h).2.2; omega) List.nodup_range
  · exact List.Nodup.map (fun a b h => by have := (legCode_inj h).2.2; omega) List.nodup_range
  · intro a ha b hb hab
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hb
    have := (legCode_inj hab).2.2
    simp only [List.mem_range] at hm hm'
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx <;>
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨j, _, le_rfl, by omega, rfl⟩

/-! ## Pieces without codes -/

section Nil

variable (ws : WordProgram)

theorem codesAt_crossP (s c : Bool) (p : ℕ × Bool) (o : ℕ) : codesAt (Cat.crossProgram ws s c p) o = [] := by
  simp [codesAt, leavesFrom, mcode, PlusCatalogue.crossProgram]

theorem codesAt_crossPinv (s c : Bool) (p : ℕ × Bool) (o : ℕ) : codesAt (Cat.crossPinv ws s c p) o = [] := by
  simp only [PlusCatalogue.crossPinv, codesAt_comp, codesAt_tensor, codesAt_cup, codesAt_identity, codesAt_cap,
    codesAt_crossP, List.append_nil]

theorem codesAt_crossRight (s c : Bool) : ∀ (ps : List (ℕ × Bool)) (o : ℕ), codesAt (Cat.crossRight ws s c ps) o = []
  | [], o => codesAt_identity _ _
  | p :: ps, o => by
    simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, codesAt_comp, codesAt_tensor, codesAt_crossPinv,
      codesAt_idPorts, codesAt_identity, codesAt_crossRight s c ps, List.append_nil]

theorem codesAt_crossLeftRev (s c : Bool) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    codesAt (Cat.crossLeftRev ws s c ps) o = []
  | [], o => codesAt_identity _ _
  | p :: ps, o => by
    simp only [PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, codesAt_comp, codesAt_tensor, codesAt_crossP,
      codesAt_idPorts, codesAt_identity, codesAt_crossLeftRev s c ps, List.append_nil]

theorem codesAt_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (o : ℕ) : codesAt (Cat.crossLeft ws s c ps) o = [] :=
  codesAt_crossLeftRev ws s c ps.reverse o

end Nil

/-! ## The tree -/

section Tree

variable (ws : WordProgram) (i : ℕ) (s : Bool)

theorem legCodesIn_readoutMap (k : ℕ) : ∀ (d p j : ℕ) {e : CExpr P.R.signature},
    Cat.readoutMap ws (Cat.legTag ws) i s k d p j = some e → LegCodesIn i j (j + 1) e
  | 0, p, j, e, h => by
    simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at h
    obtain ⟨kk, -, rfl⟩ := h
    exact legCodesIn_wrapOcc ws i j kk _ _
  | d + 1, p, j, e, h => by
    simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨xz, -, inner, hin, rfl⟩ := h
    have hi := legCodesIn_readoutMap k d xz.2 j hin
    exact LegCodesIn.comp_nil_left (by simp [codesAt_tensor, codesAt_identity, codesAt_cup])
      (LegCodesIn.comp_nil_left (by simp [codesAt_tensor, codesAt_identity, codesAt_crossRight])
        (LegCodesIn.tensor_nil_left (codesAt_identity _ _) (LegCodesIn.tensor_nil_right hi (codesAt_identity _ _))))

mutual
theorem legCodesIn_treeMap : ∀ (t : RTree) (j : ℕ) {e : CExpr P.R.signature} {j' : ℕ},
    Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j') → j < j' ∧ LegCodesIn i j j' e
  | .equality cs, j, e, j', h => legCodesIn_forestMap cs j h
  | .crossing _ p inv c, j, e, j', h => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
    obtain ⟨cj, hcj, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hlt, hc⟩ := legCodesIn_treeMap c j hcj
    refine ⟨hlt, ?_⟩
    exact LegCodesIn.comp_nil_left (by simp [codesAt_tensor, codesAt_identity, codesAt_cup])
      (LegCodesIn.comp_nil_left (by simp [codesAt_tensor, codesAt_identity, codesAt_crossRight])
        (LegCodesIn.tensor_nil_left (codesAt_identity _ _) (LegCodesIn.tensor_nil_right hc (codesAt_identity _ _))))
  | .readout _ k p d, j, e, j', h => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
    obtain ⟨e₀, he₀, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨by omega, (legCodesIn_readoutMap ws i s k d p j he₀).mono le_rfl (by omega)⟩
  | .corner _, j, e, j', h => by simp [PlusCatalogue.treeMap] at h

theorem legCodesIn_forestMap : ∀ (cs : RForest) (j : ℕ) {e : CExpr P.R.signature} {j' : ℕ},
    Cat.forestMap ws (Cat.legTag ws) i s cs j = some (e, j') → j < j' ∧ LegCodesIn i j j' e
  | .nil, j, e, j', h => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, j', h => legCodesIn_treeMap t j h
  | .cons t (.cons t' rest), j, e, j', h => by
    simp only [PlusCatalogue.forestMap, PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨dup, ⟨kd, -, rfl⟩, tj, htj, rj, hrj, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ht₁, ht₂⟩ := legCodesIn_treeMap t (j + 1) htj
    obtain ⟨hr₁, hr₂⟩ := legCodesIn_forestMap (.cons t' rest) tj.2 hrj
    refine ⟨by omega, ?_⟩
    exact LegCodesIn.comp (legCodesIn_wrapOcc ws i j kd _ _)
      (LegCodesIn.tensor hr₂ ht₂ (.inr le_rfl) ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩)
      (.inl le_rfl) ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
end

end Tree

/-- **The codes of the expansion of a detached tree are distinct codes of legs of its node.** -/
theorem codes_detached {R : Record} {j w : ℕ} {t : RTree} (he : R.exprs[j]? = some (.detached t w))
    {X : CExpr P.R.signature} (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X) :
    (codesAt X 0).Nodup ∧ ∀ x ∈ codesAt X 0, (legOfCode x).1 = j := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [plusAt_eq Cat _ K R j hj, hej] at hX
  simp only [PlusCatalogue.nodePlus] at hX
  split at hX
  · rename_i m hm
    simp only [PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hX
    obtain ⟨incl, ⟨k₀, -, rfl⟩, one, ⟨k₁, -, rfl⟩, tm, htm, two, ⟨k₂, -, rfl⟩, l, -, rfl⟩ := hX
    obtain ⟨htlt, htc⟩ := legCodesIn_treeMap R.program j (Cat.side m) t 2 htm
    have h1 := LegCodesIn.comp (lo := 1) (hi := tm.2) (legCodesIn_wrapOcc (Cat := Cat) R.program j 1 k₁ [] [Cat.colourLetter (Cat.side m) false]) htc (.inl le_rfl)
      ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
    have h2 := LegCodesIn.tensor_nil_left (codesAt_identity (S := P.R.signature) (Cat.colourPort R.program (Cat.side m) true) 0)
      (LegCodesIn.tensor_nil_right h1 (codesAt_identity (S := P.R.signature) (Cat.colourPort R.program (Cat.side m) false) 0))
    have h3 := LegCodesIn.comp_nil_left (i := j) (lo := tm.2) (hi := tm.2 + 1)
      (f := .tensor (.identity (Cat.colourPort R.program (Cat.side m) true))
        (Cat.crossLeft R.program (Cat.side m) false (Cat.ports R.program (dualItems l))))
      (by rw [codesAt_tensor, codesAt_identity, codesAt_crossLeft]; rfl)
      (LegCodesIn.tensor_nil_right (legCodesIn_wrapOcc (Cat := Cat) R.program j tm.2 k₂
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] []) (codesAt_idPorts (Cat := Cat) R.program (Cat.ports R.program (dualItems l)) 0))
    have h4 := LegCodesIn.comp (lo := 1) (hi := tm.2 + 1) h2 h3 (.inl le_rfl) ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
    have h := LegCodesIn.comp (lo := 0) (hi := tm.2 + 1) (legCodesIn_wrapOcc (Cat := Cat) R.program j 0 k₀ (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) h4 (.inl le_rfl)
      ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
    refine ⟨h.1, fun x hx => ?_⟩
    obtain ⟨jj, o, -, -, rfl⟩ := h.2 x hx
    rw [legOfCode_legCode]
  · cases hX

end SymPlGH.Paper.Section14Record
