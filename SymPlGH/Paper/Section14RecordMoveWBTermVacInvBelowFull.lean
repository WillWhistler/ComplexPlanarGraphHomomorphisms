module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBelowSep

/-!
# The unshaded bigon on records: the nodes below after the vacuum step (Theorem 14.10, `The content`)

After the vacuum step the nodes below the contents of the faces and below the maps of the forms are visited once each,
and nothing below a content lies below the map of a form of another node (`vacFull_belowSep`): below the emitted
vector and `G` lie fresh nodes of the disk step and the nodes below the old map `J`, below the content of the face
beyond and its map fresh nodes of its step and the nodes below the old content and map; the old separation does the
rest.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem belowSep_iff (s : Record) : s.BelowSep ↔
    ((s.faces.map fun f => f.2.2).flatMap (BelowOf s)).Nodup ∧ ((s.forms.map BVForm.map).flatMap (BelowOf s)).Nodup ∧
      ∀ f ∈ s.faces, ∀ fm ∈ s.forms, fm.node ≠ f.2.2 → ∀ x ∈ BelowOf s f.2.2, x ∉ BelowOf s fm.map := Iff.rfl

/-- **The nodes below after the vacuum step.** -/
theorem vacFull_belowSep (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    (r.vacFull ops i).BelowSep := by
  have hS := C.stage
  obtain ⟨-, -, ⟨fm, hfm, -, -⟩, ⟨fm₂, hfm₂, -, -⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact hS.belowSep
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hA, O₂, -, B₂, -, -, -, -, -, -, -, -, -⟩ := vac_disk_stage C hF hK hdim PL ops M hbl hvac hfm hL
  obtain ⟨⟨new, hFS⟩, hpR, heR, -, -, B', -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  set r₁ := r.vacTrees i (K.wire N) with hr₁
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ with hr₂
  set rf := vacRotStep ops r (r.vacSplit i (K.wire N)).2 (vacJuxtStep ops N r.program.length
    (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r₂, fm₂))) with hrf
  set r' := r.vacFull ops i with hr'
  set dV := vacDiskNode r.exprs.length fm.right with hdV
  set dM := vacDiskMap r.exprs.length fm.right with hdM
  have Bk := hS.exprBackward
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  have hne := C.site.ne
  have hcne : fm.node ≠ fm₂.node := by rw [hnode, hnode₂]; exact contents_ne hS.contentsFree.1 hfi hfj hne
  have hn₀ := (hF.1 fm hmem).1
  have hm₀ := (hF.1 fm hmem).2.1
  have hn₂ := (hF.1 fm₂ hmem₂).1
  have hm₂ := (hF.1 fm₂ hmem₂).2.1
  -- the lengths and the old nodes below
  have he₂ : r₂.exprs = r.exprs ++ vacDiskNodes ops ops.unitTag r.exprs.length fm.map r.program.length
      r₁.program.length (r₁.program.length + 1) fm.right := hA.exprs
  have he' : r'.exprs = r₂.exprs ++ new := hFS.exprs
  have l₂ : r.exprs.length ≤ r₂.exprs.length := by rw [he₂, List.length_append]; omega
  have l' : r₂.exprs.length ≤ r'.exprs.length := by rw [he', List.length_append]; omega
  have oldB : ∀ u < r.exprs.length, BelowOf r' u = BelowOf r u := fun u hu => by
    rw [belowOf_old he' B₂ (by omega), belowOf_old he₂ Bk hu]
  have ltB : ∀ u < r.exprs.length, ∀ x ∈ BelowOf r u, x < r.exprs.length := fun u hu => belowOf_lt Bk hu
  -- the disk
  obtain ⟨Fd, Fdm, nFd, nFdm, rFd, pdV, pdM⟩ := vac_disk_below ops ops.unitTag r.program.length r₁.program.length
    (r₁.program.length + 1) fm.map fm.right (s := r₁) (R := r₂) he₂ Bk B₂ hm₀
  rw [belowOf_congr (show r₁.exprs = r.exprs from rfl)] at pdV pdM
  have bdV : (BelowOf r' dV).Perm (Fd ++ BelowOf r fm.map) := by
    rw [belowOf_old he' B₂ hA.node_new.2]; exact pdV
  have bdM : (BelowOf r' dM).Perm (Fdm ++ BelowOf r fm.map) := by
    rw [belowOf_old he' B₂ hA.map_new.2]; exact pdM
  -- the face beyond
  have B'' : rf.1.ExprsBackward := exprsBackward_congr heR.symm B'
  obtain ⟨Fn, Fm, nFn, nFm, rFn, pbV, pbM⟩ := vac_beyond_below ops r N r.program.length (r.vacSplit i (K.wire N)).1
    (r.vacSplit i (K.wire N)).2 r₂ fm₂ B₂ B'' (by omega) (by omega)
  have bbV : (BelowOf r' rf.2.node).Perm (Fn ++ BelowOf r fm₂.node) := by
    rw [belowOf_congr heR, ← belowOf_old he₂ Bk hn₂]; exact pbV
  have bbM : (BelowOf r' rf.2.map).Perm (Fm ++ BelowOf r fm₂.map) := by
    rw [belowOf_congr heR, ← belowOf_old he₂ Bk hm₂]; exact pbM
  -- the old separation
  obtain ⟨sa, sb, sc⟩ := (belowSep_iff r).mp hS.belowSep
  obtain ⟨na, da⟩ := nodup_flatMap_parts_of sa
  obtain ⟨nb, db⟩ := nodup_flatMap_parts_of sb
  -- the contents and the forms of `r'`
  have hc₁ := vacTrees_contents r i (K.wire N)
  have hC : r'.faces.map (fun f => f.2.2) =
      ((r.faces.map fun f => f.2.2).set (r.vacFaceIdx i) dV).set (r.vacFaceIdx (r.graph.vacKb i)) rf.2.node := by
    rw [hFS.faces, map_content_modify, hA.faces, map_content_modify, hc₁]
  have hFo : r'.forms = (r.forms.map fun h => if h.node = fm.node then ⟨dV, fm.right, none, dM⟩ else h).map
      fun h => if h.node = fm₂.node then rf.2 else h := by
    rw [hFS.forms, hA.forms]; rfl
  -- notation
  set fi := r.vacFaceIdx i with hfid
  set fj := r.vacFaceIdx (r.graph.vacKb i) with hfjd
  set Lc := r.faces.map fun f => f.2.2 with hLc
  have hLcl : Lc.length = r.faces.length := by simp [hLc]
  have cLt : ∀ k (hk : k < Lc.length), Lc[k] < r.exprs.length := fun k hk => by
    simp only [hLc, List.getElem_map]
    obtain ⟨g, hg', e⟩ := hF.2 _ (List.getElem_mem (by rw [← hLcl]; exact hk)); rw [← e]; exact (hF.1 g hg').1
  have cfi : Lc[fi]'(by rw [hLcl]; exact hfi) = fm.node := by
    simp only [hLc, List.getElem_map]; rw [hnode, List.getD_eq_getElem _ _ hfi]
  have cfj : Lc[fj]'(by rw [hLcl]; exact hfj) = fm₂.node := by
    simp only [hLc, List.getElem_map]; rw [hnode₂, List.getD_eq_getElem _ _ hfj]
  have rD : ∀ x ∈ Fd ++ Fdm, r.exprs.length ≤ x ∧ x < r₂.exprs.length := rFd
  have rB : ∀ x ∈ Fn ++ Fm, r₂.exprs.length ≤ x ∧ x < rf.1.exprs.length := rFn
  -- the index of a form among the forms
  have formIdx : ∀ {g₀ : BVForm}, g₀ ∈ r.forms → ∃ m, ∃ hm : m < r.forms.length, r.forms[m] = g₀ :=
    fun h => by obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp h; exact ⟨m, hm, e⟩
  have mapNd : ∀ {g₀ : BVForm}, g₀ ∈ r.forms → (BelowOf r g₀.map).Nodup := fun h => by
    obtain ⟨m, hm, rfl⟩ := formIdx h
    have := nb m (by simpa using hm); simpa using this
  have mapDj : ∀ {g₀ g₁ : BVForm}, g₀ ∈ r.forms → g₁ ∈ r.forms → g₀ ≠ g₁ →
      ∀ x ∈ BelowOf r g₀.map, x ∉ BelowOf r g₁.map := fun h₀ h₁ hne x hx hx' => by
    obtain ⟨m₀, hm₀, rfl⟩ := formIdx h₀
    obtain ⟨m₁, hm₁, rfl⟩ := formIdx h₁
    have := db m₀ (by simpa using hm₀) m₁ (by simpa using hm₁) (fun e => hne (by subst e; rfl)) x
    simp only [List.getElem_map] at this
    exact this hx hx'
  have nodeInj : ∀ {g₀ g₁ : BVForm}, g₀ ∈ r.forms → g₁ ∈ r.forms → g₀.node = g₁.node → g₀ = g₁ :=
    fun h₀ h₁ e => List.inj_on_of_nodup_map hS.formsNodup.1 h₀ h₁ e
  have cDj : ∀ k (hk : k < Lc.length) l (hl : l < Lc.length), k ≠ l →
      ∀ x ∈ BelowOf r Lc[k], x ∉ BelowOf r Lc[l] := fun k hk l hl hkl => da k hk l hl hkl
  have cmDj : ∀ k (hk : k < Lc.length) {g₀ : BVForm}, g₀ ∈ r.forms → g₀.node ≠ Lc[k] →
      ∀ x ∈ BelowOf r Lc[k], x ∉ BelowOf r g₀.map := fun k hk g₀ hg₀ hne => by
    have hk' : k < r.faces.length := by rw [← hLcl]; exact hk
    have := sc (r.faces[k]) (List.getElem_mem hk') g₀ hg₀ (by simpa [hLc] using hne)
    simpa [hLc] using this
  have cNe : ∀ k (hk : k < Lc.length) l (hl : l < Lc.length), k ≠ l → Lc[k] ≠ Lc[l] := fun k hk l hl hkl e =>
    hkl ((List.Nodup.getElem_inj_iff hS.contentsFree.1).mp e)
  -- the new contents, index by index
  set Lc' := (Lc.set fi dV).set fj rf.2.node with hLc'
  have hl' : Lc'.length = Lc.length := by simp [hLc']
  have getC : ∀ k (hk : k < Lc'.length), Lc'[k] = if k = fj then rf.2.node else if k = fi then dV else
      Lc[k]'(by rw [← hl']; exact hk) := fun k hk => by
    simp only [hLc', List.getElem_set]
    by_cases h₁ : fj = k
    · subst h₁; simp
    · by_cases h₂ : fi = k
      · subst h₂; simp [h₁, Ne.symm h₁]
      · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  set Fc : ℕ → List ℕ := fun k => if k = fj then Fn else if k = fi then Fd else [] with hFc
  set Oc : ℕ → List ℕ := fun k => BelowOf r (if k = fi then fm.map else Lc.getD k 0) with hOc
  have hpc : ∀ k (hk : k < Lc'.length), (BelowOf r' Lc'[k]).Perm (Fc k ++ Oc k) := by
    intro k hk
    have hk₀ : k < Lc.length := by rw [← hl']; exact hk
    rw [getC k hk]
    by_cases hj : k = fj
    · subst hj
      simp only [hFc, hOc, ↓reduceIte, Ne.symm hne, if_neg (Ne.symm hne)]
      rw [List.getD_eq_getElem _ _ hk₀, cfj]; exact bbV
    · by_cases hi : k = fi
      · subst hi; simp only [hFc, hOc, ↓reduceIte, hj]; exact bdV
      · simp only [hFc, hOc, hj, hi, ↓reduceIte, List.nil_append]
        rw [List.getD_eq_getElem _ _ hk₀, oldB _ (cLt k hk₀)]
  have decC : ∀ k (hk : k < Lc'.length), ∀ x ∈ BelowOf r' Lc'[k], x ∈ Fc k ∨ x ∈ Oc k := fun k hk x hx =>
    List.mem_append.mp ((hpc k hk).subset hx)
  have FcR : ∀ k, ∀ x ∈ Fc k, r.exprs.length ≤ x ∧ (k = fi → x < r₂.exprs.length) ∧ (k = fj → r₂.exprs.length ≤ x) := by
    intro k x hx
    simp only [hFc] at hx
    by_cases hj : k = fj
    · rw [if_pos hj] at hx
      have := rB x (List.mem_append_left _ hx)
      exact ⟨by omega, fun h => absurd (h.symm.trans hj) hne, fun _ => this.1⟩
    · rw [if_neg hj] at hx
      by_cases hi : k = fi
      · rw [if_pos hi] at hx
        have := rD x (List.mem_append_left _ hx)
        exact ⟨this.1, fun _ => this.2, fun h => absurd h hj⟩
      · rw [if_neg hi] at hx; simp at hx
  have OcR : ∀ k (hk : k < Lc.length), ∀ x ∈ Oc k, x < r.exprs.length := by
    intro k hk x hx
    simp only [hOc] at hx
    split at hx
    · exact ltB _ hm₀ x hx
    · rw [List.getD_eq_getElem _ _ hk] at hx; exact ltB _ (cLt k hk) x hx
  -- the new maps, form by form
  set I₁ : BVForm → BVForm := fun h => if h.node = fm.node then ⟨dV, fm.right, none, dM⟩ else h with hI₁
  set I₂ : BVForm → BVForm := fun h => if h.node = fm₂.node then rf.2 else h with hI₂
  have hdV₀ : r.exprs.length ≤ dV := hA.node_new.1
  have I₂₁ : ∀ g₀ : BVForm, g₀ ∈ r.forms → (g₀.node = fm.node → I₂ (I₁ g₀) = ⟨dV, fm.right, none, dM⟩ ∧ g₀ = fm) ∧
      (g₀.node = fm₂.node → I₂ (I₁ g₀) = rf.2 ∧ g₀ = fm₂) ∧
      (g₀.node ≠ fm.node → g₀.node ≠ fm₂.node → I₂ (I₁ g₀) = g₀) := by
    intro g₀ hg₀
    refine ⟨fun h => ⟨?_, nodeInj hg₀ hmem h⟩, fun h => ⟨?_, nodeInj hg₀ hmem₂ h⟩, fun h₁ h₂ => ?_⟩
    · simp only [hI₁, hI₂, h, ↓reduceIte]; rw [if_neg (by show dV ≠ fm₂.node; omega)]
    · have : g₀.node ≠ fm.node := by rw [h]; exact Ne.symm hcne
      rw [show I₁ g₀ = g₀ from if_neg this]
      show (if g₀.node = fm₂.node then rf.2 else g₀) = rf.2
      rw [if_pos h]
    · simp only [hI₁, hI₂, h₁, h₂, ↓reduceIte]
  set Fmf : BVForm → List ℕ := fun g₀ => if g₀.node = fm.node then Fdm else if g₀.node = fm₂.node then Fm else []
    with hFmf
  have hpm : ∀ g₀ ∈ r.forms, (BelowOf r' (I₂ (I₁ g₀)).map).Perm (Fmf g₀ ++ BelowOf r g₀.map) := by
    intro g₀ hg₀
    obtain ⟨a₁, a₂, a₃⟩ := I₂₁ g₀ hg₀
    by_cases h₁ : g₀.node = fm.node
    · obtain ⟨e, rfl⟩ := a₁ h₁; rw [e]; simp only [hFmf, ↓reduceIte]; exact bdM
    · by_cases h₂ : g₀.node = fm₂.node
      · obtain ⟨e, rfl⟩ := a₂ h₂; rw [e]; simp only [hFmf, h₁, ↓reduceIte]; exact bbM
      · rw [a₃ h₁ h₂]; simp only [hFmf, h₁, h₂, ↓reduceIte, List.nil_append]
        rw [oldB _ (hF.1 g₀ hg₀).2.1]
  have FmR : ∀ g₀, ∀ x ∈ Fmf g₀, r.exprs.length ≤ x ∧ (g₀.node = fm.node → x < r₂.exprs.length) ∧
      (g₀.node ≠ fm.node → r₂.exprs.length ≤ x) := by
    intro g₀ x hx
    simp only [hFmf] at hx
    by_cases h₁ : g₀.node = fm.node
    · rw [if_pos h₁] at hx
      have := rD x (List.mem_append_right _ hx)
      exact ⟨this.1, fun _ => this.2, fun h => absurd h₁ h⟩
    · rw [if_neg h₁] at hx
      by_cases h₂ : g₀.node = fm₂.node
      · rw [if_pos h₂] at hx
        have := rB x (List.mem_append_right _ hx)
        exact ⟨by omega, fun h => absurd h h₁, fun _ => this.1⟩
      · rw [if_neg h₂] at hx; simp at hx
  refine (belowSep_iff r').mpr ⟨?_, ?_, ?_⟩
  · rw [hC]
    refine nodup_flatMap_parts Lc' (BelowOf r') Fc Oc hpc (fun k hk => ?_) (fun k hk => ?_)
      (fun k hk l hl x hx hx' => ?_) (fun k hk l hl hkl x hx hx' => ?_) (fun k hk l hl hkl x hx hx' => ?_)
    · simp only [hFc]; split
      · exact nFn
      · split
        · exact nFd
        · exact List.nodup_nil
    · simp only [hOc]; split
      · exact mapNd hmem
      · rw [List.getD_eq_getElem _ _ (by rw [← hl']; exact hk)]
        have := na k (by rw [← hl']; exact hk); simpa [hLc] using this
    · have := (FcR k x hx).1; have := OcR l (by rw [← hl']; exact hl) x hx'; omega
    · have a := FcR k x hx; have b := FcR l x hx'
      by_cases hk₁ : k = fj
      · by_cases hl₁ : l = fi
        · have := a.2.2 hk₁; have := b.2.1 hl₁; omega
        · simp only [hFc, if_neg hl₁] at hx'
          by_cases hl₂ : l = fj
          · exact hkl (hk₁.trans hl₂.symm)
          · rw [if_neg hl₂] at hx'; simp at hx'
      · by_cases hk₂ : k = fi
        · by_cases hl₁ : l = fj
          · have := a.2.1 hk₂; have := b.2.2 hl₁; omega
          · simp only [hFc, if_neg hl₁] at hx'
            by_cases hl₂ : l = fi
            · exact hkl (hk₂.trans hl₂.symm)
            · rw [if_neg hl₂] at hx'; simp at hx'
        · simp only [hFc, if_neg hk₁, if_neg hk₂] at hx; simp at hx
    · have hk₀ : k < Lc.length := by rw [← hl']; exact hk
      have hl₀ : l < Lc.length := by rw [← hl']; exact hl
      simp only [hOc] at hx hx'
      by_cases hk₁ : k = fi
      · rw [if_pos hk₁] at hx
        rw [if_neg (fun h => hkl (hk₁.trans h.symm)), List.getD_eq_getElem _ _ hl₀] at hx'
        refine cmDj l hl₀ hmem ?_ x hx' hx
        intro e; apply hkl; subst hk₁
        rw [← cfi] at e
        exact ((List.Nodup.getElem_inj_iff hS.contentsFree.1).mp e)
      · rw [if_neg hk₁, List.getD_eq_getElem _ _ hk₀] at hx
        by_cases hl₁ : l = fi
        · rw [if_pos hl₁] at hx'
          refine cmDj k hk₀ hmem ?_ x hx hx'
          intro e; apply hk₁; rw [hl₁] at *
          rw [← cfi] at e
          exact ((List.Nodup.getElem_inj_iff hS.contentsFree.1).mp e.symm)
        · rw [if_neg hl₁, List.getD_eq_getElem _ _ hl₀] at hx'
          exact cDj k hk₀ l hl₀ hkl x hx hx'
  · rw [hFo, List.map_map, List.map_map]
    refine nodup_flatMap_parts (r.forms.map (BVForm.map ∘ I₂ ∘ I₁)) (BelowOf r')
      (fun k => Fmf (r.forms.getD k ⟨0, none, none, 0⟩)) (fun k => BelowOf r (r.forms.getD k ⟨0, none, none, 0⟩).map)
      (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk l hl x hx hx' => ?_) (fun k hk l hl hkl x hx hx' => ?_)
      (fun k hk l hl hkl x hx hx' => ?_)
    · have hk' : k < r.forms.length := by simpa using hk
      simp only [List.getElem_map, Function.comp_apply, List.getD_eq_getElem _ _ hk']
      exact hpm _ (List.getElem_mem hk')
    · have hk' : k < r.forms.length := by simpa using hk
      simp only [hFmf, List.getD_eq_getElem _ _ hk']
      split
      · exact nFdm
      · split
        · exact nFm
        · exact List.nodup_nil
    · have hk' : k < r.forms.length := by simpa using hk
      simp only [List.getD_eq_getElem _ _ hk']
      exact mapNd (List.getElem_mem hk')
    · have hk' : k < r.forms.length := by simpa using hk
      have hl' : l < r.forms.length := by simpa using hl
      simp only [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hl'] at hx hx'
      have := (FmR _ x hx).1
      have := ltB _ (hF.1 _ (List.getElem_mem hl')).2.1 x hx'
      omega
    · have hk' : k < r.forms.length := by simpa using hk
      have hl' : l < r.forms.length := by simpa using hl
      simp only [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hl'] at hx hx'
      have a := FmR _ x hx; have b := FmR _ x hx'
      have hkl' : r.forms[k] ≠ r.forms[l] := fun e =>
        hkl ((List.Nodup.getElem_inj_iff (List.Nodup.of_map _ hS.formsNodup.1)).mp e)
      by_cases h₁ : r.forms[k].node = fm.node
      · by_cases h₂ : r.forms[l].node = fm.node
        · exact hkl' ((nodeInj (List.getElem_mem hk') hmem h₁).trans (nodeInj (List.getElem_mem hl') hmem h₂).symm)
        · have := a.2.1 h₁; have := b.2.2 h₂; omega
      · by_cases h₂ : r.forms[l].node = fm.node
        · have := a.2.2 h₁; have := b.2.1 h₂; omega
        · simp only [hFmf, if_neg h₁, if_neg h₂] at hx hx'
          by_cases h₃ : r.forms[k].node = fm₂.node
          · by_cases h₄ : r.forms[l].node = fm₂.node
            · exact hkl' ((nodeInj (List.getElem_mem hk') hmem₂ h₃).trans
                (nodeInj (List.getElem_mem hl') hmem₂ h₄).symm)
            · rw [if_neg h₄] at hx'; simp at hx'
          · rw [if_neg h₃] at hx; simp at hx
    · have hk' : k < r.forms.length := by simpa using hk
      have hl' : l < r.forms.length := by simpa using hl
      simp only [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hl'] at hx hx'
      exact mapDj (List.getElem_mem hk') (List.getElem_mem hl') (fun e =>
        hkl ((List.Nodup.getElem_inj_iff (List.Nodup.of_map _ hS.formsNodup.1)).mp e)) x hx hx'
  · intro f hf g hg hng x hx hx'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
    have hk₀ : k < Lc'.length := by rw [← hC]; simpa using hk
    have hcont : (r'.faces[k]).2.2 = Lc'[k] := by
      have := congrArg (fun l => l[k]?) hC
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk₀] at this
      simpa using this
    rw [hcont] at hx hng
    rw [hFo] at hg
    obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg₁
    change (I₂ (I₁ g₀)).node ≠ Lc'[k] at hng
    change x ∈ BelowOf r' (I₂ (I₁ g₀)).map at hx'
    have hk₁ : k < Lc.length := by rw [← hl']; exact hk₀
    obtain ⟨a₁, a₂, a₃⟩ := I₂₁ g₀ hg₀
    rcases decC k hk₀ x hx with hxF | hxO <;>
      rcases List.mem_append.mp ((hpm g₀ hg₀).subset hx') with hyF | hyO
    · -- fresh and fresh
      have a := FcR k x hxF; have b := FmR g₀ x hyF
      rw [getC k hk₀] at hng
      by_cases hj : k = fj
      · rw [if_pos hj] at hng
        by_cases h₁ : g₀.node = fm.node
        · have := a.2.2 hj; have := b.2.1 h₁; omega
        · by_cases h₂ : g₀.node = fm₂.node
          · exact hng (by rw [(a₂ h₂).1])
          · simp only [hFmf, if_neg h₁, if_neg h₂] at hyF; simp at hyF
      · rw [if_neg hj] at hng
        by_cases hi : k = fi
        · rw [if_pos hi] at hng
          by_cases h₁ : g₀.node = fm.node
          · exact hng (by rw [(a₁ h₁).1])
          · have := a.2.1 hi; have := b.2.2 h₁; omega
        · simp only [hFc, if_neg hj, if_neg hi] at hxF; simp at hxF
    · have := (FcR k x hxF).1; have := ltB _ (hF.1 g₀ hg₀).2.1 x hyO; omega
    · have := OcR k hk₁ x hxO; have := (FmR g₀ x hyF).1; omega
    · -- old and old
      simp only [hOc] at hxO
      rw [getC k hk₀] at hng
      by_cases hi : k = fi
      · rw [if_pos hi] at hxO
        have hj : ¬ k = fj := fun h => hne (hi.symm.trans h)
        rw [if_neg hj, if_pos hi] at hng
        by_cases h₁ : g₀.node = fm.node
        · exact hng (by rw [(a₁ h₁).1])
        · exact mapDj hmem hg₀ (fun e => h₁ (by rw [← e])) x hxO hyO
      · rw [if_neg hi, List.getD_eq_getElem _ _ hk₁] at hxO
        refine cmDj k hk₁ hg₀ ?_ x hxO hyO
        by_cases hj : k = fj
        · rw [if_pos hj] at hng
          intro e
          by_cases h₂ : g₀.node = fm₂.node
          · exact hng (by rw [(a₂ h₂).1])
          · apply h₂; rw [e]; subst hj; exact cfj
        · rw [if_neg hj, if_neg hi] at hng
          intro e
          by_cases h₁ : g₀.node = fm.node
          · exact cNe _ (by rw [hLcl]; exact hfi) k hk₁ (fun h => hi h.symm) (by rw [cfi, ← h₁, e])
          · by_cases h₂ : g₀.node = fm₂.node
            · exact cNe _ (by rw [hLcl]; exact hfj) k hk₁ (fun h => hj h.symm) (by rw [cfj, ← h₂, e])
            · exact hng (by rw [a₃ h₁ h₂]; exact e)

end SymPlGH.Paper.Section14Record
