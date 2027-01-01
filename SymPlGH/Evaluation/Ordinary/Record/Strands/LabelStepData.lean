module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTestValues
public import SymPlGH.Evaluation.Ordinary.Record.WitnessFit

/-!
# The data of the steps of the prefix witness

Lemma 17.26 (Use precisely those raw positions as the key $\kappa$, including old positions if consulted).

* **Keys at raw positions** (`keyOf`): a tuple read at a list of raw positions. Two tuples have the same key exactly
  when they agree at the positions (`keyOf_eq_iff`), and the key is a congruence of every coordinatewise operation
  (`keyOf_labelCongruence`). Label references resolve alike at tuples agreeing at their tag positions
  (`map_refLab_eq_of_getD`).
* **Counting**: a built expression has one coupon per role layer (`couponCount_foldl`), and the labelled references of
  the roles and of the readers of layers are as many as their role and reader layers (`length_layerRefsSL`,
  `length_layerReaderRefsSL`).
* **The atoms of a decorated expression** take the decorations at the counters of their coupons and readers
  (`mem_atoms_decorateL`), so the decorated expression depends only on the decorations there (`decorateL_congr`).
* **The template of a prefix**: the decorations of the whole compiled expression agree with those of its first groups
  on their counters (`compiledRefsL_take`, `compiledReaderRefsL_take`), so the template of the decorated prefix state
  of the first groups is the labelled compiled template of these groups (`template_decorateL_prefixExpr`).
* **The key of a group step** (`groupKeyPos`): the raw positions of the tag references of the atoms of the group,
  from the state of the prefix before it (`prefixStateL`, `groupRefsL`), and the tag positions of the label references
  of the input wires of its role. The atoms of the decorated group take references of the group
  (`refs_mem_groupRefsL`), so tuples agreeing at the key give the group the same labelled list kernel
  (`lkval_group_eq_of_key`) and resolve the label references of the input wires alike (`inputLabs_eq_of_key`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

section Keys

variable {D : ℕ} [NeZero D]

/-- The raw positions of a list inside tuples of length `m`. -/
def keyPosAt (ps : List ℕ) (m : ℕ) : List (Fin m) :=
  ps.filterMap fun p => if h : p < m then some ⟨p, h⟩ else none

/-- **The key of a tuple at a list of raw positions**: the tuple read at the positions inside it. -/
def keyOf (ps : List ℕ) {m : ℕ} (z : Fin m → Fin D) : Fin (keyPosAt ps m).length → Fin D :=
  fun i => z ((keyPosAt ps m).get i)

/-- **Two tuples have the same key exactly when they agree at the raw positions.** -/
theorem keyOf_eq_iff (ps : List ℕ) {m : ℕ} (z z' : Fin m → Fin D) :
    keyOf ps z = keyOf ps z' ↔ ∀ p ∈ ps, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0 := by
  constructor
  · intro h p hp
    by_cases hm : p < m
    · have hmem : (⟨p, hm⟩ : Fin m) ∈ keyPosAt ps m :=
        List.mem_filterMap.mpr ⟨p, hp, by simp only [hm, ↓reduceDIte]⟩
      obtain ⟨i, hi⟩ := List.get_of_mem hmem
      have e := congrFun h i
      simp only [keyOf, hi] at e
      rw [getD_ofFn_of_lt z hm, getD_ofFn_of_lt z' hm, e]
    · rw [getD_ofFn_of_le z (by omega), getD_ofFn_of_le z' (by omega)]
  · intro h
    funext i
    obtain ⟨q, hq, hqi⟩ := List.mem_filterMap.mp (List.get_mem (keyPosAt ps m) i)
    by_cases hqm : q < m
    · simp only [hqm, ↓reduceDIte, Option.some.injEq] at hqi
      have e := h q hq
      rw [getD_ofFn_of_lt z hqm, getD_ofFn_of_lt z' hqm] at e
      show z ((keyPosAt ps m).get i) = z' ((keyPosAt ps m).get i)
      rw [← hqi]
      exact e
    · simp only [hqm, ↓reduceDIte, reduceCtorEq] at hqi

/-- **The key at raw positions is a congruence of every coordinatewise operation.** -/
theorem keyOf_labelCongruence (ps : List ℕ) {m : ℕ} (operation : Fin D → Fin D → Fin D → Fin D)
    (support : (Fin m → Fin D) → Prop) :
    SymPlGH.Core.LabelCongruence operation support (keyOf (D := D) ps (m := m)) := by
  intro a b c a' b' c' _ _ _ _ _ _ ea eb ec
  funext i
  have h1 : a ((keyPosAt ps m).get i) = a' ((keyPosAt ps m).get i) := congrFun ea i
  have h2 : b ((keyPosAt ps m).get i) = b' ((keyPosAt ps m).get i) := congrFun eb i
  have h3 : c ((keyPosAt ps m).get i) = c' ((keyPosAt ps m).get i) := congrFun ec i
  show operation (a ((keyPosAt ps m).get i)) (b ((keyPosAt ps m).get i)) (c ((keyPosAt ps m).get i)) =
    operation (a' ((keyPosAt ps m).get i)) (b' ((keyPosAt ps m).get i)) (c' ((keyPosAt ps m).get i))
  rw [h1, h2, h3]

/-- The key positions are at most the positions. -/
theorem length_keyPosAt_le (ps : List ℕ) (m : ℕ) : (keyPosAt ps m).length ≤ ps.length :=
  List.length_filterMap_le _ _

/-- **Label references resolve alike at tuples agreeing at their tag positions.** -/
theorem map_refLab_eq_of_getD {nC : ℕ} (rs : List (LabRef nC)) (za zb : List (Fin D))
    (h : ∀ r ∈ rs, za.getD r.2.1.2 0 = zb.getD r.2.1.2 0) :
    rs.map (refLab (za, za)) = rs.map (refLab (zb, zb)) :=
  List.map_congr_left fun r hr => by simp only [refLab, refTag, ite_self, h r hr]

end Keys

namespace Ribbon

section Counts

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- The number of role layers. -/
def roleLayerCount : List (Layer N W) → ℕ
  | [] => 0
  | ⟨_, .read _⟩ :: rest => roleLayerCount rest
  | ⟨_, .role _⟩ :: rest => roleLayerCount rest + 1

/-- The layer references have one entry per layer. -/
theorem length_layerRefsSL : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ), (layerRefsSL ρ cfg Ls w rs ls t).length = roleLayerCount Ls
  | [], _, _, _, _ => rfl
  | ⟨_, .read _⟩ :: rest, _, _, _, _ => by
    simp only [layerRefsSL, roleLayerCount]
    exact length_layerRefsSL rest _ _ _ _
  | ⟨_, .role _⟩ :: rest, _, _, _, _ => by
    simp only [layerRefsSL, roleLayerCount, List.length_cons]
    rw [length_layerRefsSL rest]

/-- The reader references have one entry per layer. -/
theorem length_layerReaderRefsSL : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ), (layerReaderRefsSL ρ cfg Ls w rs ls t).length = readCount Ls
  | [], _, _, _, _ => rfl
  | ⟨_, .read _⟩ :: rest, _, _, _, _ => by
    simp only [layerReaderRefsSL, readCount, List.length_cons]
    rw [length_layerReaderRefsSL rest]
  | ⟨_, .role _⟩ :: rest, _, _, _, _ => by
    simp only [layerReaderRefsSL, readCount]
    exact length_layerReaderRefsSL rest _ _ _ _

/-- Shifting layers does not change the role layer count. -/
theorem roleLayerCount_shiftBy (k : ℕ) : ∀ Ls : List (Layer N W),
    roleLayerCount (Ls.map (Layer.shiftBy k)) = roleLayerCount Ls
  | [] => rfl
  | ⟨_, .read _⟩ :: rest => by
    simp only [List.map_cons, Layer.shiftBy, roleLayerCount]
    exact roleLayerCount_shiftBy k rest
  | ⟨_, .role _⟩ :: rest => by
    simp only [List.map_cons, Layer.shiftBy, roleLayerCount]
    rw [← roleLayerCount_shiftBy k rest]

/-- Shifting layers does not change the read count. -/
theorem readCount_shiftBy (k : ℕ) : ∀ Ls : List (Layer N W), readCount (Ls.map (Layer.shiftBy k)) = readCount Ls
  | [] => rfl
  | ⟨_, .read _⟩ :: rest => by
    simp only [List.map_cons, Layer.shiftBy, readCount]
    rw [← readCount_shiftBy k rest]
  | ⟨_, .role _⟩ :: rest => by
    simp only [List.map_cons, Layer.shiftBy, readCount]
    exact readCount_shiftBy k rest

/-- **A built expression has one coupon per role layer.** -/
theorem couponCount_foldl (w₀ : List (CompiledLetter N)) : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (w' : List (CompiledLetter N))
    (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)),
    Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ → couponCount e' = couponCount e + roleLayerCount Ls
  | [], w, e, w', e', h => by
    simp only [List.foldl_nil, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h.symm]
    rfl
  | ℓ :: Ls, w, e, w', e', h => by
    simp only [List.foldl_cons, buildStep] at h
    split_ifs at h with hf
    · rw [couponCount_foldl w₀ Ls _ _ w' e' h]
      simp only [couponCount]
      erw [couponCount_castExpr, couponCount_layerExpr]
      obtain ⟨pos, op⟩ := ℓ
      cases op with
      | read a => simp only [roleLayerCount]; omega
      | role k => simp only [roleLayerCount]; omega
    · exfalso
      clear hf
      induction Ls with
      | nil => simp at h
      | cons _ _ ih => exact ih (by simpa [buildStep] using h)

end Counts

section Atoms

variable {n : ℕ} {S : CouponSignature n} {nC : ℕ} (f fr : ℕ → TagRefsL nC)

/-- **The atoms of a decorated expression take the decorations at the counters** of its coupons and readers. -/
theorem mem_atoms_decorateL : ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ) (a : RefAtomL (withReaders S) nC),
    a ∈ PExpr.atoms (decorateL f fr e i t) →
      (∃ k, i ≤ k ∧ k < i + couponCount e ∧ a.2 = f k) ∨ (∃ k, t ≤ k ∧ k < t + tagCount e ∧ a.2 = fr k)
  | _, _, .coupon _, i, _, a, ha => by
    simp only [decorateL, atoms_castP, PExpr.atoms, List.mem_singleton] at ha
    exact Or.inl ⟨i, le_refl _, by simp only [couponCount]; omega, by rw [ha]⟩
  | _, _, .id _, _, _, a, ha => by simp [decorateL, PExpr.atoms] at ha
  | _, _, .read _, _, t, a, ha => by
    simp only [decorateL, atoms_castP, PExpr.atoms, List.mem_singleton] at ha
    exact Or.inr ⟨t, le_refl _, by simp only [tagCount]; omega, by rw [ha]⟩
  | _, _, .comp e₁ e₂, i, t, a, ha => by
    simp only [decorateL, PExpr.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · rcases mem_atoms_decorateL e₁ i t a ha with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
      · exact Or.inl ⟨k, h1, by simp only [couponCount]; omega, h3⟩
      · exact Or.inr ⟨k, h1, by simp only [tagCount]; omega, h3⟩
    · rcases mem_atoms_decorateL e₂ _ _ a ha with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
      · exact Or.inl ⟨k, by omega, by simp only [couponCount]; omega, h3⟩
      · exact Or.inr ⟨k, by omega, by simp only [tagCount]; omega, h3⟩
  | _, _, .tensor e₁ e₂, i, t, a, ha => by
    simp only [decorateL, PExpr.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · rcases mem_atoms_decorateL e₁ i t a ha with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
      · exact Or.inl ⟨k, h1, by simp only [couponCount]; omega, h3⟩
      · exact Or.inr ⟨k, h1, by simp only [tagCount]; omega, h3⟩
    · rcases mem_atoms_decorateL e₂ _ _ a ha with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
      · exact Or.inl ⟨k, by omega, by simp only [couponCount]; omega, h3⟩
      · exact Or.inr ⟨k, by omega, by simp only [tagCount]; omega, h3⟩

/-- **A decorated expression depends only on the decorations at the counters of its coupons and readers.** -/
theorem decorateL_congr {f' fr' : ℕ → TagRefsL nC} : ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ),
    (∀ k, i ≤ k → k < i + couponCount e → f k = f' k) → (∀ k, t ≤ k → k < t + tagCount e → fr k = fr' k) →
      decorateL f fr e i t = decorateL f' fr' e i t
  | _, _, .coupon _, i, _, hf, _ => by
    simp only [decorateL]
    rw [hf i le_rfl (by simp only [couponCount]; omega)]
  | _, _, .id _, _, _, _, _ => rfl
  | _, _, .read _, _, t, _, hfr => by
    simp only [decorateL]
    rw [hfr t le_rfl (by simp only [tagCount]; omega)]
  | _, _, .comp e₁ e₂, i, t, hf, hfr => by
    simp only [decorateL]
    rw [decorateL_congr e₁ i t (fun k h1 h2 => hf k h1 (by simp only [couponCount]; omega))
        (fun k h1 h2 => hfr k h1 (by simp only [tagCount]; omega)),
      decorateL_congr e₂ _ _ (fun k h1 h2 => hf k (by omega) (by simp only [couponCount]; omega))
        (fun k h1 h2 => hfr k (by omega) (by simp only [tagCount]; omega))]
  | _, _, .tensor e₁ e₂, i, t, hf, hfr => by
    simp only [decorateL]
    rw [decorateL_congr e₁ i t (fun k h1 h2 => hf k h1 (by simp only [couponCount]; omega))
        (fun k h1 h2 => hfr k h1 (by simp only [tagCount]; omega)),
      decorateL_congr e₂ _ _ (fun k h1 h2 => hf k (by omega) (by simp only [couponCount]; omega))
        (fun k h1 h2 => hfr k (by omega) (by simp only [tagCount]; omega))]

end Atoms

section Templates

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {m R : ℕ} (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R)) (readerL : Fin T.letters → List (LocalEntry m R))

/-- The labelled references of the roles of the first groups are those of all the groups. -/
theorem compiledRefsL_take (groups : List (Group N W)) (j k : ℕ)
    (hk : k < 1 + roleLayerCount ((groups.take j).flatMap (Group.layers ρ.words))) :
    compiledRefsL ρ cfg groups k = compiledRefsL ρ cfg (groups.take j) k := by
  have hflat : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    conv_lhs => rw [← List.take_append_drop j groups]
    rw [List.flatMap_append]
  unfold compiledRefsL
  rw [hflat, layerRefsSL_append, ← List.cons_append]
  refine List.getD_append _ _ _ _ ?_
  rw [List.length_cons, length_layerRefsSL]
  omega

/-- The labelled references of the readers of the first groups are those of all the groups. -/
theorem compiledReaderRefsL_take (groups : List (Group N W)) (j k : ℕ)
    (hk : k < readCount ((groups.take j).flatMap (Group.layers ρ.words))) :
    compiledReaderRefsL ρ cfg groups k = compiledReaderRefsL ρ cfg (groups.take j) k := by
  have hflat : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    conv_lhs => rw [← List.take_append_drop j groups]
    rw [List.flatMap_append]
  unfold compiledReaderRefsL
  rw [hflat, layerReaderRefsSL_append]
  refine List.getD_append _ _ _ _ ?_
  rw [length_layerReaderRefsSL]
  exact hk

/-- **The template of the decorated prefix state of the first groups is the labelled compiled template of these
groups.** -/
theorem template_decorateL_prefixExpr (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    RefExprL.template s (couponsWithReaders couponL readerL)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) =
      compiledTemplateSL ρ cfg s couponL readerL (groups.take j) := by
  have hce : couponCount e = roleLayerCount ((groups.take j).flatMap (Group.layers ρ.words)) := by
    have := couponCount_foldl ρ [.even] _ [.even] (Expr.id _) w e hb
    simpa only [couponCount, zero_add] using this
  have hte : tagCount e = readCount ((groups.take j).flatMap (Group.layers ρ.words)) := by
    have := tagCount_foldl ρ [.even] _ [.even] (Expr.id _) w e hb
    simpa only [tagCount, zero_add] using this
  have hcR : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have htR : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have hcP : couponCount (prefixExpr ρ e) = 1 + couponCount e := by
    simp only [prefixExpr, couponCount, hcR]
    rw [couponCount_castExpr]
  have htP : tagCount (prefixExpr ρ e) = tagCount e := by
    simp only [prefixExpr, tagCount, htR]
    rw [tagCount_castExpr, zero_add]
  rw [decorateL_congr _ _ (f' := compiledRefsL ρ cfg (groups.take j)) (fr' := compiledReaderRefsL ρ cfg (groups.take j))
    (prefixExpr ρ e) 0 0
    (fun k _ hk => compiledRefsL_take ρ cfg groups j k (by rw [hcP, hce] at hk; omega))
    (fun k _ hk => compiledReaderRefsL_take ρ cfg groups j k (by rw [htP, hte] at hk; omega))]
  set f := compiledRefsL ρ cfg (groups.take j) with hfdef
  set fr := compiledReaderRefsL ρ cfg (groups.take j) with hfrdef
  set cLR := couponsWithReaders couponL readerL with hcLR
  have hL := templateL_decorateL_foldl ρ cfg s couponL readerL f fr (rootRefsL cfg) [.even]
    ((groups.take j).flatMap (Group.layers ρ.words)) [.even] (Expr.id _) w e [(false, 0)] [codeLab unitTrCode]
    (0 + 1) (0 + 0) hb
    (fun j => by
      rw [hfdef]
      simp only [couponCount, tagCount, compiledRefsL]
      rw [show 0 + 1 + 0 + j = j + 1 by omega, List.getD_cons_succ])
    (fun j => by
      rw [hfrdef]
      simp only [tagCount, compiledReaderRefsL]
      rw [show 0 + 0 + 0 + j = j by omega])
  have hc := decorateL_castExpr f fr (output_root_eq ρ) rfl e (0 + 1) (0 + 0)
  have step : RefExprL.template s cLR (decorateL f fr (prefixExpr ρ e) 0 0) =
      RefExprL.template s cLR (decorateL f fr (rootExpr ρ) 0 0) ++
        RefExprL.template s cLR (decorateL f fr (castExpr (output_root_eq ρ) rfl e) (0 + couponCount (rootExpr ρ))
          (0 + tagCount (rootExpr ρ))) := rfl
  have hid : RefExprL.template s cLR (decorateL f fr (Expr.id (S := T.signature)
      (List.map ρ.letter [CompiledLetter.even])) (0 + 1) (0 + 0)) = [] := rfl
  have hs0 : ∀ l : List (RefEntryL m R (withReaders T.signature).coupons (1 + 2 * N)), l.map (shiftRefL 0) = l :=
    fun l => by
      refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
      obtain ⟨⟨a, b, c⟩, rest⟩ := x
      simp [shiftRefL]
  have hB : RefExprL.template s cLR (decorateL f fr (castExpr (output_root_eq ρ) rfl e) (0 + couponCount (rootExpr ρ))
      (0 + tagCount (rootExpr ρ))) =
      (layersSL ρ cfg s couponL readerL ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
        [codeLab unitTrCode] 0).flatMap fun ℓ => ℓ.2.2.map (shiftRefL ℓ.1) := by
    rw [hcR, htR, hc]
    exact (templateL_castP _ _ s cLR _).trans (hL.trans (by rw [hid, List.nil_append]; rfl))
  have hf0 : f 0 = rootRefsL cfg := by rw [hfdef]; rfl
  have hA : RefExprL.template s cLR (decorateL f fr (rootExpr ρ) 0 0) =
      (couponL (ρ.coupon .root)).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL cfg)) := by
    rw [← hf0]
    exact (congrArg (RefExprL.template s cLR)
      (decorateL_castExpr f fr (ρ.input_eq .root) rfl (Expr.coupon (S := T.signature) (ρ.coupon .root)) 0 0 :
        decorateL f fr (rootExpr ρ) 0 0 = _)).trans
      ((templateL_castP _ _ s cLR _).trans (templateL_decorateL_coupon f fr s couponL readerL _ 0 0))
  first | rw [step, hA, hB] | (rw [step]; dsimp only; rw [hA, hB])
  unfold compiledTemplateSL compiledLayersSL
  rw [List.flatMap_cons, hs0]

end Templates

section Group

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The state of the prefix of the first `j` groups**: its word, the references and label references of its
positions, and the reader count. -/
abbrev prefixStateL (groups : List (Group N W)) (j : ℕ) :
    List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ :=
  layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0

/-- **The labelled references of the atoms of a group** from a state: its roles, then its readers. -/
def groupRefsL (g : Group N W) (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    List (TagRefsL (1 + 2 * N)) :=
  layerRefsSL ρ cfg (g.layers ρ.words) st.1 st.2.1 st.2.2.1 st.2.2.2 ++
    layerReaderRefsSL ρ cfg (g.layers ρ.words) st.1 st.2.1 st.2.2.1 st.2.2.2

/-- **The key of a group step**: the raw positions of the tag references of the atoms of the group, and the tag
positions of the label references of the input wires of its role. -/
def groupKeyPos (g : Group N W) (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    List ℕ :=
  (groupRefsL ρ cfg g st).flatMap (fun r => [r.1.1.2, r.1.2.1.2, r.1.2.2.2]) ++
    ((st.2.2.1.drop g.posOf).take g.role.input.length).map fun r => r.2.1.2

/-- The entries in the middle part of a concatenation after a head. -/
theorem getD_cons_append_mem {α : Type} (r : α) (A B C : List α) (dflt : α) {k : ℕ} (hk : k < B.length) :
    (r :: (A ++ (B ++ C))).getD (1 + A.length + k) dflt ∈ B := by
  rw [show 1 + A.length + k = (A.length + k) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by omega), show A.length + k - A.length = k by omega,
    List.getD_append _ _ _ _ hk, List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

/-- The entries in the middle part of a concatenation. -/
theorem getD_append_mem {α : Type} (A B C : List α) (dflt : α) {k : ℕ} (hk : k < B.length) :
    (A ++ (B ++ C)).getD (A.length + k) dflt ∈ B := by
  rw [List.getD_append_right _ _ _ _ (by omega), show A.length + k - A.length = k by omega,
    List.getD_append _ _ _ _ hk, List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

/-- **The atoms of the decorated group take labelled references of the group**, from the state of the prefix before
it. -/
theorem refs_mem_groupRefsL (groups : List (Group N W)) (j : ℕ) (g : Group N W) (hg : groups[j]? = some g)
    {w : List (CompiledLetter N)} (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (gl : Expr T.signature (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter))
    (hgl : (g.atZero.layers ρ.words).foldl (buildStep ρ g.role.input) (some ⟨g.role.input, Expr.id _⟩) =
      some ⟨g.role.output ρ.words, gl⟩)
    (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (ha : a ∈ PExpr.atoms (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
      (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e))) :
    a.2 ∈ groupRefsL ρ cfg g (prefixStateL ρ cfg groups j) := by
  have hj : j < groups.length := by
    by_contra hj
    rw [List.getElem?_eq_none (by omega)] at hg
    exact absurd hg (by simp)
  have hgj : groups[j] = g := by
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hg
    exact hg
  have hflat : groups.flatMap (Group.layers ρ.words) = (groups.take j).flatMap (Group.layers ρ.words) ++
      (g.layers ρ.words ++ (groups.drop (j + 1)).flatMap (Group.layers ρ.words)) := by
    conv_lhs => rw [← List.take_append_drop j groups, List.drop_eq_getElem_cons hj, hgj]
    rw [List.flatMap_append, List.flatMap_cons]
  have hcR : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have htR : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have hce : couponCount e = roleLayerCount ((groups.take j).flatMap (Group.layers ρ.words)) := by
    have := couponCount_foldl ρ [.even] _ [.even] (Expr.id _) w e hb
    simpa only [couponCount, zero_add] using this
  have hte : tagCount e = readCount ((groups.take j).flatMap (Group.layers ρ.words)) := by
    have := tagCount_foldl ρ [.even] _ [.even] (Expr.id _) w e hb
    simpa only [tagCount, zero_add] using this
  have hcg : couponCount gl = roleLayerCount (g.layers ρ.words) := by
    have := couponCount_foldl ρ g.role.input _ g.role.input (Expr.id _) _ gl hgl
    rw [Group.layers_shiftBy, roleLayerCount_shiftBy]
    simpa only [couponCount, zero_add] using this
  have htg : tagCount gl = readCount (g.layers ρ.words) := by
    have := tagCount_foldl ρ g.role.input _ g.role.input (Expr.id _) _ gl hgl
    rw [Group.layers_shiftBy, readCount_shiftBy]
    simpa only [tagCount, zero_add] using this
  rcases mem_atoms_decorateL _ _ gl _ _ a ha with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
  · rw [h3]
    refine List.mem_append_left _ ?_
    obtain ⟨k', rfl⟩ : ∃ k', k = 1 + couponCount e + k' := ⟨k - (1 + couponCount e), by omega⟩
    have hk' : k' < (layerRefsSL ρ cfg (g.layers ρ.words) (prefixStateL ρ cfg groups j).1
        (prefixStateL ρ cfg groups j).2.1 (prefixStateL ρ cfg groups j).2.2.1
        (prefixStateL ρ cfg groups j).2.2.2).length := by
      rw [length_layerRefsSL, ← hcg]
      omega
    unfold compiledRefsL
    rw [hflat, layerRefsSL_append, layerRefsSL_append, hce,
      ← length_layerRefsSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
        [codeLab unitTrCode] 0]
    exact getD_cons_append_mem _ _ _ _ _ hk'
  · rw [h3]
    refine List.mem_append_right _ ?_
    obtain ⟨k', rfl⟩ : ∃ k', k = tagCount e + k' := ⟨k - tagCount e, by omega⟩
    have hk' : k' < (layerReaderRefsSL ρ cfg (g.layers ρ.words) (prefixStateL ρ cfg groups j).1
        (prefixStateL ρ cfg groups j).2.1 (prefixStateL ρ cfg groups j).2.2.1
        (prefixStateL ρ cfg groups j).2.2.2).length := by
      rw [length_layerReaderRefsSL, ← htg]
      omega
    unfold compiledReaderRefsL
    rw [hflat, layerReaderRefsSL_append, layerReaderRefsSL_append, hte,
      ← length_layerReaderRefsSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
        [codeLab unitTrCode] 0]
    exact getD_append_mem _ _ _ _ hk'

/-- **Tuples agreeing at the key of a group step resolve the label references of the input wires of its role
alike.** -/
theorem inputLabs_eq_of_key {d : ℕ} [NeZero d] {kt : ℕ} (a b : Fin kt → Fin d) (g : Group N W)
    (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ)
    (hkey : ∀ p ∈ groupKeyPos ρ cfg g st, (List.ofFn a).getD p 0 = (List.ofFn b).getD p 0) :
    ((st.2.2.1.drop g.posOf).take g.role.input.length).map (refLab (List.ofFn a, List.ofFn a)) =
      ((st.2.2.1.drop g.posOf).take g.role.input.length).map (refLab (List.ofFn b, List.ofFn b)) :=
  map_refLab_eq_of_getD _ _ _ fun r hr => hkey r.2.1.2 (List.mem_append_right _ (List.mem_map_of_mem hr))

end Group

section GroupKernels

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (cfg : ConfigRule N W)

/-- **Tuples agreeing at the key of a group step give the decorated group the same labelled list kernel.** -/
theorem lkval_group_eq_of_key {kt : ℕ} (a b : Fin kt → Fin d) (groups : List (Group N W)) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (gl : Expr T.signature (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter))
    (hgl : (g.atZero.layers ρ.words).foldl (buildStep ρ g.role.input) (some ⟨g.role.input, Expr.id _⟩) =
      some ⟨g.role.output ρ.words, gl⟩)
    (hkey : ∀ p ∈ groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j), (List.ofFn a).getD p 0 = (List.ofFn b).getD p 0) :
    PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
          (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)) =
      PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par b)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
          (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)) := by
  refine lkval_compiledKerL_eq_of_rawKey ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _
    ((rawKey_eq_iff _ a b).mpr fun p hp => hkey p ?_)
  obtain ⟨a', ha', hp'⟩ := List.mem_flatMap.mp hp
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨a'.2, refs_mem_groupRefsL ρ cfg groups j g hg e hb gl hgl a' ha', hp'⟩)

end GroupKernels

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
