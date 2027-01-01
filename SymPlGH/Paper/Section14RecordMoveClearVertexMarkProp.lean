module

public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkLegs

/-!
# The marks dropped, with the values, at a gap after an unmarked child (proof of Theorem 14.10, `Clearing`)

`DropRes` is the result of dropping the marks of a normal form below a stack, with the values: a normal form of the
tree without the marks, its legs `Ax` renamed to `Bx`, below the stack with its first or last sides renamed (`As` to
`Bs`), whose cups are the old cups with the block `M` around the marks replaced by `M'`; summing over the sides of
the chains over the marks gives the cups `M'` from `M` (`DropV`). Rebuilding the parent of a child without marks
before the marked rest (`rebuild_right_V`) absorbs a renaming of the first sides into the cup block of the gap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The stack after the marks are dropped**: kept, or its first sides renamed (with no cups before the block around
the marks), or its second sides renamed (with no cups after it). -/
def StackRelC (ps ps' : List (Word × List ℕ × List ℕ)) (As Bs : List ℕ) (cu₁ cu₂ : List (Word × List ℕ × List ℕ)) :
    Prop :=
  (ps' = ps ∧ As = [] ∧ Bs = []) ∨
    (∃ N : List (List ℕ), List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) ps N ∧
      ps' = StripStack.withNear ps N ∧ As = nearFlat ps ∧ Bs = N.flatten ∧ cu₁ = []) ∨
    (∃ F : List (List ℕ), List.Forall₂ (fun (x : Word × List ℕ × List ℕ) f => f.length = x.1.length) ps F ∧
      ps' = StripStack.withFar ps F ∧ As = farFlat ps ∧ Bs = F.reverse.flatten ∧ cu₂ = [])

/-- **The result of dropping the marks of a normal form below `ps`, with the values** (see the module comment). -/
def DropRes (L : ℕ → Letter) (rng : ℕ → ℕ) (ps : StripStack) (X₀ : CTree) (ch : List CTree)
    (cu : List (Word × List ℕ × List ℕ)) : Prop :=
  ∃ (ps' : StripStack) (cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)) (As Bs Ax Bx Bn : List ℕ),
    StackRelC ps ps' As Bs cu₁ cu₂ ∧ As.length = Bs.length ∧
    (∀ n ∈ Ax, n ∈ X₀.legs) ∧ Ax.length = Bx.length ∧ Ax.Nodup ∧
    Pushes ps' (X₀.mapLegs (renameLegs Ax Bx)) (ch.filter fun c => !c.isMarkChain) (cu₁ ++ M' ++ cu₂) ∧
    cu = cu₁ ++ M ++ cu₂ ∧
    DropV L rng ch M M' (As ++ Ax) (Bs ++ Bx) Bn ∧
    (∀ n ∈ ghostLegs ch, n ∈ nearFlat ps ++ farFlat ps → n ∈ As) ∧
    (∀ n ∈ ghostLegs ch, n ∈ X₀.legs → n ∈ Ax) ∧
    (∀ n ∈ ghostLegs ch, n ∈ nearFlat ps ++ X₀.legs ++ farFlat ps ++ cupLegs cu) ∧
    (∀ n ∈ Bs ++ Bx ++ Bn, n ∈ cupLegs M) ∧ (∀ n ∈ cupLegs M', n ∈ cupLegs M) ∧
    (∀ y ∈ M, (∃ n ∈ y.2.1 ++ y.2.2, n ∈ ghostLegs ch) ∨ (y.2.1 = [] ∧ y.2.2 = [])) ∧
    (∀ n ∈ cupLegs M, n ∉ ghostLegs ch → n ∈ Bs ++ Bx ++ Bn ∨ n ∈ cupLegs M') ∧ (∀ n ∈ Bn, n ∈ cupLegs M')

/-! ## Moving the values -/

theorem DropV.of_ghost {L : ℕ → Letter} {rng : ℕ → ℕ} {ch ch' : List CTree}
    {M M' : List (Word × List ℕ × List ℕ)} {A B Bn : List ℕ} (h : DropV L rng ch M M' A B Bn)
    (hg : ghostLegs ch' = ghostLegs ch) (hp : ∀ ℓ, ghostProd ch' ℓ = ghostProd ch ℓ) :
    DropV L rng ch' M M' A B Bn := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun n hn => hg ▸ h₁ n hn, h₂, h₃, fun ℓ G hran hG => ?_⟩
  rw [hg]
  rw [sumVars_congr rng _ _ (fun ℓ₁ => ghostProd ch ℓ₁ * cupsVal M ℓ₁ * G ℓ₁) ℓ (fun ℓ₁ => by rw [hp])]
  exact h₄ ℓ G hran fun ℓ₁ ℓ₂ hl => hG ℓ₁ ℓ₂ fun n hn => hl n (by rw [hg] at hn; exact hn)

theorem map_append_inj {f : ℕ → Letter} {A₁ A₂ B₁ B₂ : List ℕ} (hl : A₁.length = B₁.length)
    (h : (A₁ ++ A₂).map f = (B₁ ++ B₂).map f) : A₁.map f = B₁.map f ∧ A₂.map f = B₂.map f := by
  rw [List.map_append, List.map_append] at h
  exact List.append_inj h (by simp [hl])

/-- **The renamed legs in another order.** -/
theorem DropV.swap {L : ℕ → Letter} {rng : ℕ → ℕ} {ch : List CTree} {M M' : List (Word × List ℕ × List ℕ)}
    {A₁ A₂ A₃ B₁ B₂ B₃ Bn : List ℕ} (h : DropV L rng ch M M' (A₁ ++ A₂ ++ A₃) (B₁ ++ B₂ ++ B₃) Bn)
    (l₁ : A₁.length = B₁.length) (l₂ : A₂.length = B₂.length) (hd : ∀ n ∈ A₁, n ∉ A₂) :
    DropV L rng ch M M' (A₂ ++ A₁ ++ A₃) (B₂ ++ B₁ ++ B₃) Bn := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hl₁₂ : (A₁ ++ A₂).length = (B₁ ++ B₂).length := by simp [l₁, l₂]
  obtain ⟨e₁₂, e₃⟩ := map_append_inj hl₁₂ h₃
  obtain ⟨e₁, e₂⟩ := map_append_inj l₁ e₁₂
  have hren : renameLegs (A₁ ++ A₂ ++ A₃) (B₁ ++ B₂ ++ B₃) = renameLegs (A₂ ++ A₁ ++ A₃) (B₂ ++ B₁ ++ B₃) :=
    funext (renameLegs_swap l₁ l₂ hd)
  refine ⟨fun n hn => h₁ n (by simp only [List.mem_append] at hn ⊢; tauto), by simp at h₂ ⊢; omega,
    by simp only [List.map_append, e₁, e₂, e₃], fun ℓ G hran hG => ?_⟩
  rw [← hren]
  refine h₄ ℓ G (fun n hn => hran n (by simp only [List.mem_append] at hn ⊢; tauto)) fun ℓ₁ ℓ₂ hl => hG ℓ₁ ℓ₂ ?_
  intro n hn
  refine hl n ?_
  simp only [List.mem_append] at hn ⊢
  tauto

theorem cupLegs_nil_cv : cupLegs ([] : List (Word × List ℕ × List ℕ)) = [] := rfl

theorem renameLegs_nil_cv (n : ℕ) : renameLegs [] [] n = n := renameLegs_of_not_mem [] (List.not_mem_nil)

theorem map_fst_blockWithSnd : ∀ (β : List (List ℕ × List ℕ)) (S : List (List ℕ)), β.length = S.length →
    (blockWithSnd β S).map Prod.fst = β.map Prod.fst
  | [], [], _ => rfl
  | g :: β, s :: S, h => by simp [blockWithSnd, map_fst_blockWithSnd β S (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_snd_blockWithSnd : ∀ (β : List (List ℕ × List ℕ)) (S : List (List ℕ)), β.length = S.length →
    (blockWithSnd β S).map Prod.snd = S
  | [], [], _ => rfl
  | g :: β, s :: S, h => by simp [blockWithSnd, map_snd_blockWithSnd β S (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_fst_blockWithFst : ∀ (β : List (List ℕ × List ℕ)) (F : List (List ℕ)), β.length = F.length →
    (blockWithFst β F).map Prod.fst = F
  | [], [], _ => rfl
  | g :: β, f :: F, h => by simp [blockWithFst, map_fst_blockWithFst β F (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_snd_blockWithFst : ∀ (β : List (List ℕ × List ℕ)) (F : List (List ℕ)), β.length = F.length →
    (blockWithFst β F).map Prod.snd = β.map Prod.snd
  | [], [], _ => rfl
  | g :: β, f :: F, h => by simp [blockWithFst, map_snd_blockWithFst β F (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem reverse_flatten_cv (N : List (List ℕ)) : (N.map List.reverse).reverse.flatten = N.flatten.reverse := by
  rw [List.reverse_flatten]

theorem joinVal_map_cv (u v : List ℕ) (f : ℕ → ℕ) (ℓ : ℕ → ℕ) :
    joinVal u v (ℓ ∘ f) = joinVal (u.map f) (v.map f) ℓ := by
  simp [joinVal, List.map_map]

theorem nodup_disj {l : List ℕ} (h : l.Nodup) {n : ℕ} {A B : List ℕ} (hc : A.count n + B.count n ≤ l.count n)
    (ha : n ∈ A) (hb : n ∈ B) : False := by
  have := count_le_one_of_nodup h n
  have := one_le_count_of_mem ha
  have := one_le_count_of_mem hb
  omega


theorem map_fst_withFar : ∀ (ps : List (Word × List ℕ × List ℕ)) (F : List (List ℕ)), ps.length = F.length →
    (StripStack.withFar ps F).map Prod.fst = ps.map Prod.fst
  | [], [], _ => rfl
  | x :: ps, f :: F, h => by simp [StripStack.withFar, map_fst_withFar ps F (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_fst_withNear : ∀ (ps : List (Word × List ℕ × List ℕ)) (N : List (List ℕ)), ps.length = N.length →
    (StripStack.withNear ps N).map Prod.fst = ps.map Prod.fst
  | [], [], _ => rfl
  | x :: ps, n :: N, h => by simp [StripStack.withNear, map_fst_withNear ps N (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem cupBlock_withFar (ps : List (Word × List ℕ × List ℕ)) (F : List (List ℕ)) (β : List (List ℕ × List ℕ))
    (h : ps.length = F.length) : cupBlock (StripStack.withFar ps F) β = cupBlock ps β := by
  simp only [cupBlock, map_fst_withFar ps F h]

theorem cupBlock_withNear (ps : List (Word × List ℕ × List ℕ)) (N : List (List ℕ)) (β : List (List ℕ × List ℕ))
    (h : ps.length = N.length) : cupBlock (StripStack.withNear ps N) β = cupBlock ps β := by
  simp only [cupBlock, map_fst_withNear ps N h]

theorem nodup_nearFlat_stackRight {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)}
    (hl : ps.length = β.length) {l : List ℕ} (hnd : l.Nodup)
    (hc : ∀ n, ((β.map Prod.snd).reverse.flatten).count n ≤ l.count n) : (nearFlat (stackRight ps β)).Nodup :=
  nodup_of_count hnd fun n => by rw [count_nearFlat_stackRight ps β hl]; exact hc n

theorem block_lengths_eq {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β) :
    ((β.map Prod.fst).reverse.flatten).length = ((β.map Prod.snd).reverse.flatten).length := by
  induction hb with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.length_append, ih,
      List.flatten_cons, List.flatten_nil, List.append_nil, h.1, h.2]

theorem mg_of_fst {u v G : List ℕ} (hl : u.length = v.length) (h : ∀ n ∈ u, n ∈ G) :
    (∃ n ∈ u ++ v, n ∈ G) ∨ (u = [] ∧ v = []) := by
  cases u with
  | nil => exact .inr ⟨rfl, List.eq_nil_of_length_eq_zero (by simpa using hl.symm)⟩
  | cons a u => exact .inl ⟨a, by simp, h a List.mem_cons_self⟩

theorem mg_of_snd {u v G : List ℕ} (hl : u.length = v.length) (h : ∀ n ∈ v, n ∈ G) :
    (∃ n ∈ u ++ v, n ∈ G) ∨ (u = [] ∧ v = []) := by
  cases v with
  | nil => exact .inr ⟨List.eq_nil_of_length_eq_zero (by simpa using hl), rfl⟩
  | cons a v => exact .inl ⟨a, by simp, h a List.mem_cons_self⟩

theorem mg_congr {M : List (Word × List ℕ × List ℕ)} {G G' : List ℕ} (hG : G' = G)
    (h : ∀ y ∈ M, (∃ n ∈ y.2.1 ++ y.2.2, n ∈ G) ∨ (y.2.1 = [] ∧ y.2.2 = [])) :
    ∀ y ∈ M, (∃ n ∈ y.2.1 ++ y.2.2, n ∈ G') ∨ (y.2.1 = [] ∧ y.2.2 = []) := by
  subst hG; exact h

theorem mn_congr {M M' : List (Word × List ℕ × List ℕ)} {G G' B : List ℕ} (hG : G' = G)
    (h : ∀ n ∈ cupLegs M, n ∉ G → n ∈ B ∨ n ∈ cupLegs M') :
    ∀ n ∈ cupLegs M, n ∉ G' → n ∈ B ∨ n ∈ cupLegs M' := by
  subst hG; exact h

/-- **The marked rest after an unmarked child**: a renaming of the first sides of the rest is absorbed into the cup
block of the gap. -/
theorem rebuild_right_V {L : ℕ → Letter} {rng : ℕ → ℕ} {ps : StripStack} {β : List (List ℕ × List ℕ)} {d : CTree}
    {chd : List CTree} {cud : List (Word × List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hd : Pushes (stackLeft ps β) d chd cud) (hdn : d.NoMarks) {cs₀ : CForest} {chR : List CTree}
    {cuR : List (Word × List ℕ × List ℕ)} (hne : cs₀ ≠ .nil)
    (hnd : (nearFlat ps ++ farFlat ps ++ (d.legs ++ cs₀.legs) ++ cupLegs (cud ++ cupBlock ps β :: cuR)).Nodup)
    (hR : DropRes L rng (stackRight ps β) (.copy cs₀) chR cuR) :
    DropRes L rng ps (.copy (.cons d cs₀)) (chd ++ chR) (cud ++ cupBlock ps β :: cuR) := by
  obtain ⟨q', c₁, M, M', c₂, As, Bs, Ax, Bx, Bn, hq, hAB, hAx, hlx, hAxnd, hP, hcu, hV, hgs, hgx, hgl, hBc, hM', hMg, hMn, hBn⟩ := hR
  have hl : ps.length = β.length := hb.length_eq
  set β₁ := (β.map Prod.fst).reverse.flatten with hβ₁
  set β₂ := (β.map Prod.snd).reverse.flatten with hβ₂
  have hcount : ∀ n, (nearFlat ps ++ farFlat ps ++ (d.legs ++ cs₀.legs) ++ cupLegs (cud ++ cupBlock ps β :: cuR)).count n
      = (nearFlat ps).count n + (farFlat ps).count n + d.legs.count n + cs₀.legs.count n + (cupLegs cud).count n +
        β₁.count n + β₂.count n + (cupLegs cuR).count n := by
    intro n
    simp only [List.count_append, cupLegs_append', cupLegs_cons', cupBlock, ← hβ₁, ← hβ₂]
    omega
  have hle : ∀ n, (nearFlat ps).count n + (farFlat ps).count n + d.legs.count n + cs₀.legs.count n +
      (cupLegs cud).count n + β₁.count n + β₂.count n + (cupLegs cuR).count n ≤ 1 := fun n => by
    rw [← hcount]; exact count_le_one_of_nodup hnd n
  have hchd : chd.filter (fun c => !c.isMarkChain) = chd := chains_noMarks hd hdn
  have egl : ghostLegs (chd ++ chR) = ghostLegs chR := by
    rw [ghostLegs_append, ghostLegs_nil_of hchd, List.nil_append]
  have egp : ∀ ℓ, ghostProd (chd ++ chR) ℓ = ghostProd chR ℓ := fun ℓ => by
    rw [ghostProd_append, ghostProd_one_of hchd, one_mul]
  have hfilt : (chd ++ chR).filter (fun c => !c.isMarkChain) = chd ++ chR.filter (fun c => !c.isMarkChain) := by
    rw [List.filter_append, hchd]
  have hgw : ∀ n ∈ ghostLegs chR,
      1 ≤ β₂.count n + cs₀.legs.count n + (farFlat ps).count n + (cupLegs cuR).count n := by
    intro n hn
    have h := one_le_count_of_mem (hgl n hn)
    simp only [List.count_append, count_nearFlat_stackRight ps β hl, farFlat_stackRight ps β hl, CTree.legs] at h
    omega
  have hnot : ∀ n ∈ ghostLegs chR, n ∉ nearFlat ps ∧ n ∉ d.legs ∧ n ∉ cupLegs cud ∧ n ∉ β₁ := by
    intro n hn
    have h₁ := hgw n hn
    have h₂ := hle n
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := one_le_count_of_mem h
      omega
  have hAxs : ∀ n ∈ Ax, n ∈ cs₀.legs := fun n hn => hAx n hn
  have hdfix : d.mapLegs (renameLegs Ax Bx) = d := CTree.mapLegs_fix_cv _ d fun n hn => by
    refine renameLegs_of_not_mem _ fun h => ?_
    have h₁ := one_le_count_of_mem (hAxs n h)
    have h₂ := one_le_count_of_mem hn
    have := hle n
    omega
  obtain ⟨c', cs, rfl⟩ : ∃ c' cs, cs₀ = .cons c' cs := by
    cases cs₀ with
    | nil => exact absurd rfl hne
    | cons c' cs => exact ⟨c', cs, rfl⟩
  have hX' : (CTree.copy (.cons d (.cons c' cs))).mapLegs (renameLegs Ax Bx) =
      .copy (.cons d (.cons (c'.mapLegs (renameLegs Ax Bx)) (cs.mapLegs (renameLegs Ax Bx)))) := by
    simp only [CTree.mapLegs, CForest.mapLegs, hdfix]
  have hP' : Pushes q' (.copy (.cons (c'.mapLegs (renameLegs Ax Bx)) (cs.mapLegs (renameLegs Ax Bx))))
      (chR.filter fun c => !c.isMarkChain) (c₁ ++ M' ++ c₂) := hP
  have hlegsP : (CTree.copy (.cons d (.cons c' cs))).legs = d.legs ++ (CForest.cons c' cs).legs := rfl
  have hloc : ∀ n ∈ ghostLegs (chd ++ chR), n ∈ nearFlat ps ++ (CTree.copy (.cons d (.cons c' cs))).legs ++
      farFlat ps ++ cupLegs (cud ++ cupBlock ps β :: cuR) := by
    intro n hn
    rw [egl] at hn
    refine List.count_pos_iff.mp ?_
    have := hgw n hn
    rw [hlegsP]
    simp only [List.count_append, cupLegs_append', cupLegs_cons', cupBlock, ← hβ₁, ← hβ₂]
    omega
  have htree : ∀ n ∈ ghostLegs (chd ++ chR), n ∈ (CTree.copy (.cons d (.cons c' cs))).legs → n ∈ Ax := by
    intro n hn hm
    rw [egl] at hn
    rw [hlegsP, List.mem_append] at hm
    rcases hm with hm | hm
    · exact absurd hm (hnot n hn).2.1
    · exact hgx n hn hm
  have hcupsR : ∀ n ∈ cupLegs cuR, n ∈ cupLegs (cud ++ cupBlock ps β :: cuR) := fun n hn => by
    rw [cupLegs_append', cupLegs_cons']
    exact List.mem_append_right _ (List.mem_append_right _ hn)
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨N, hN, rfl, rfl, rfl, rfl⟩ | ⟨F, hF, rfl, rfl, rfl, rfl⟩
  · -- the stack kept
    refine ⟨ps, cud ++ cupBlock ps β :: c₁, M, M', c₂, [], [], Ax, Bx, Bn, .inl ⟨rfl, rfl, rfl⟩, rfl,
      fun n hn => by rw [hlegsP]; exact List.mem_append_right _ (hAx n hn), hlx, hAxnd, ?_, ?_, hV.of_ghost egl egp,
      ?_, htree, hloc, hBc, hM', mg_congr egl hMg, mn_congr egl hMn, hBn⟩
    · rw [hX', hfilt]
      have := Pushes.cons ps d _ _ β chd _ cud _ hb hd hP'
      simpa [List.append_assoc] using this
    · rw [hcu]; simp
    · intro n hn hm
      rw [egl] at hn
      rcases List.mem_append.mp hm with hm | hm
      · exact absurd hm (hnot n hn).1
      · exact hgs n hn (by rw [farFlat_stackRight ps β hl]; exact List.mem_append_right _ hm)
  · -- the first sides of the rest renamed: absorbed into the cup block of the gap
    have hNl : (stackRight ps β).length = N.length := hN.length_eq
    have hlen' : β.length = (N.map List.reverse).length := by
      simp only [List.length_map]; rw [← hNl, stackRight_length_cv ps β hl, hl]
    set β' := blockWithSnd β (N.map List.reverse) with hβ'
    have hb' : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
        gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β' := hb_blockWithSnd hb hN
    have e₁ : stackLeft ps β' = stackLeft ps β := stackLeft_blockWithSnd ps β _ hlen'
    have e₂ : stackRight ps β' = StripStack.withNear (stackRight ps β) N := by
      rw [stackRight_blockWithSnd ps β _ hlen', List.map_map]
      simp
    have hc1 : (cupBlock ps β').2.1 = β₁ := by
      simp only [cupBlock, hβ', map_fst_blockWithSnd β _ hlen', ← hβ₁]
    have hc2 : (cupBlock ps β').2.2 = N.flatten.reverse := by
      simp only [cupBlock, hβ', map_snd_blockWithSnd β _ hlen', reverse_flatten_cv]
    have hAs : (nearFlat (stackRight ps β)).reverse = β₂ := nearFlat_stackRight ps β hl
    have hAsc : ∀ n, (nearFlat (stackRight ps β)).count n = β₂.count n := count_nearFlat_stackRight ps β hl
    have hAsnd : (nearFlat (stackRight ps β)).Nodup := List.nodup_iff_count_le_one.mpr fun n => by
      rw [hAsc]; have := hle n; omega
    have hAsAx : ∀ n ∈ nearFlat (stackRight ps β), n ∉ Ax := by
      intro n hn hn'
      have h₁ := one_le_count_of_mem hn
      have h₂ := one_le_count_of_mem (hAxs n hn')
      have := hle n
      rw [hAsc] at h₁
      omega
    have hren : ∀ n, n ∉ nearFlat (stackRight ps β) →
        renameLegs (nearFlat (stackRight ps β) ++ Ax) (N.flatten ++ Bx) n = renameLegs Ax Bx n :=
      fun n hn => renameLegs_app_right hAB hn
    have hβ₁fix : β₁.map (renameLegs (nearFlat (stackRight ps β) ++ Ax) (N.flatten ++ Bx)) = β₁ :=
      map_fix_cv fun n hn => by
        have h₁ := one_le_count_of_mem hn
        have := hle n
        rw [hren n fun h => by have := one_le_count_of_mem h; rw [hAsc] at this; omega]
        exact renameLegs_of_not_mem _ fun h => by have := one_le_count_of_mem (hAxs n h); omega
    have hβ₂ren : β₂.map (renameLegs (nearFlat (stackRight ps β) ++ Ax) (N.flatten ++ Bx)) = N.flatten.reverse := by
      rw [← hAs, List.map_reverse,
        List.map_congr_left fun n hn => renameLegs_app_left (A₂ := Ax) (B₂ := Bx) hAB hn,
        map_renameLegs_self hAsnd hAB]
    refine ⟨ps, cud, cupBlock ps β :: M, cupBlock ps β' :: M', c₂, [], [], Ax, Bx, N.flatten ++ Bn,
      .inl ⟨rfl, rfl, rfl⟩, rfl, fun n hn => by rw [hlegsP]; exact List.mem_append_right _ (hAx n hn), hlx, hAxnd, ?_, ?_,
      ?_, ?_, htree, hloc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hX', hfilt]
      rw [← e₁] at hd
      rw [← e₂] at hP'
      have := Pushes.cons ps d _ _ β' chd _ cud _ hb' hd hP'
      simpa [List.append_assoc] using this
    · rw [hcu]; simp
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hV
      refine ⟨fun n hn => by rw [egl]; exact h₁ n (List.mem_append_right _ hn), by simpa using hlx,
        by simpa using (map_append_inj hAB h₃).2, fun ℓ G hran hG => ?_⟩
      rw [egl, sumVars_congr rng _ _ (fun ℓ₁ => ghostProd chR ℓ₁ * cupsVal M ℓ₁ * (joinVal β₁ β₂ ℓ₁ * G ℓ₁)) ℓ
        (fun ℓ₁ => by rw [egp, cupsVal_cons']; simp only [cupBlock]; ring)]
      have hG' : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, (n ∉ ghostLegs chR ∨ n ∈ nearFlat (stackRight ps β) ++ Ax) →
          ℓ₁ n = ℓ₂ n) → joinVal β₁ β₂ ℓ₁ * G ℓ₁ = joinVal β₁ β₂ ℓ₂ * G ℓ₂ := by
        intro ℓ₁ ℓ₂ hl'
        congr 1
        · unfold joinVal
          rw [List.map_congr_left fun n hn => hl' n (.inl fun hg => (hnot n hg).2.2.2 hn),
            List.map_congr_left fun n hn => hl' n (.inr (List.mem_append_left _
              (by rw [← hAs] at hn; exact List.mem_reverse.mp hn)))]
        · refine hG ℓ₁ ℓ₂ fun n hn => hl' n ?_
          rw [egl] at hn
          simp only [List.nil_append] at hn
          rcases hn with hn | hn
          · exact .inl hn
          · exact .inr (List.mem_append_right _ hn)
      rw [h₄ ℓ _ (fun n hn => hran n (by simp only [List.mem_append, List.nil_append] at hn ⊢; tauto)) hG',
        cupsVal_cons', hc1, hc2, joinVal_map_cv, hβ₁fix, hβ₂ren]
      have hGG : G (ℓ ∘ renameLegs (nearFlat (stackRight ps β) ++ Ax) (N.flatten ++ Bx)) =
          G (ℓ ∘ renameLegs ([] ++ Ax) ([] ++ Bx)) := by
        refine hG _ _ fun n hn => ?_
        simp only [Function.comp, List.nil_append]
        by_cases hm : n ∈ nearFlat (stackRight ps β)
        · exfalso
          rw [egl] at hn
          rcases hn with hn | hn
          · exact hn (h₁ n (List.mem_append_left _ hm))
          · exact hAsAx n hm (by simpa using hn)
        · rw [hren n hm]
      rw [hGG]
      ring
    · intro n hn hm
      rw [egl] at hn
      rcases List.mem_append.mp hm with hm | hm
      · exact absurd hm (hnot n hn).1
      · exfalso
        have h₁ := hgs n hn (by rw [farFlat_stackRight ps β hl]; exact List.mem_append_right _ hm)
        have h₂ := one_le_count_of_mem h₁
        have h₃ := one_le_count_of_mem hm
        have := hle n
        rw [hAsc] at h₂
        omega
    · intro n hn
      have := hBc n (by simp only [List.mem_append, List.nil_append] at hn ⊢; tauto)
      rw [cupLegs_cons']
      exact List.mem_append_right _ this
    · intro n hn
      rw [cupLegs_cons', hc1, hc2] at hn
      rw [cupLegs_cons']
      simp only [List.mem_append, List.mem_reverse] at hn ⊢
      rcases hn with (hn | hn) | hn
      · exact .inl (.inl (by simpa [cupBlock, ← hβ₁] using hn))
      · exact .inr (hBc n (by simp [hn]))
      · exact .inr (hM' n hn)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · refine mg_of_snd (by simpa [cupBlock, ← hβ₁, ← hβ₂] using block_lengths_eq hb) fun n hn => ?_
        rw [egl]
        have hn' : n ∈ β₂ := by simpa [cupBlock, ← hβ₂] using hn
        rw [← hAs] at hn'
        exact hV.1 n (List.mem_append_left _ (List.mem_reverse.mp hn'))
      · exact mg_congr egl hMg y hy
    · intro n hn hng
      rw [egl] at hng
      rw [cupLegs_cons'] at hn
      rw [cupLegs_cons', hc1, hc2]
      simp only [List.mem_append, List.mem_reverse, List.nil_append] at hn ⊢
      rcases hn with (hn | hn) | hn
      · exact .inr (.inl (.inl (by simpa [cupBlock, ← hβ₁] using hn)))
      · exfalso
        have hn' : n ∈ β₂ := by simpa [cupBlock, ← hβ₂] using hn
        rw [← hAs] at hn'
        exact hng (hV.1 n (List.mem_append_left _ (List.mem_reverse.mp hn')))
      · rcases hMn n hn hng with h | h
        · simp only [List.mem_append] at h
          tauto
        · exact .inr (.inr h)
    · intro n hn
      rw [cupLegs_cons', hc1, hc2]
      simp only [List.mem_append, List.mem_reverse] at hn ⊢
      rcases hn with hn | hn
      · exact .inl (.inr hn)
      · exact .inr (hBn n hn)
  · -- the last sides of the rest renamed: the last sides of the stack renamed
    have hFl : (stackRight ps β).length = F.length := hF.length_eq
    have hpsF : ps.length = F.length := by rw [← hFl, stackRight_length_cv ps β hl]
    have e₁ : StripStack.withFar (stackRight ps β) F = stackRight (StripStack.withFar ps F) β :=
      (stackRight_withFar ps F β hpsF hl).symm
    have e₂ : stackLeft (StripStack.withFar ps F) β = stackLeft ps β := stackLeft_withFar ps F β hpsF
    have hb' : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
        gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (StripStack.withFar ps F) β := hb_withFar hb hpsF
    rw [farFlat_stackRight ps β hl] at hAB hV hgs
    refine ⟨StripStack.withFar ps F, cud ++ cupBlock ps β :: c₁, M, M', [], farFlat ps, F.reverse.flatten, Ax, Bx,
      Bn, .inr (.inr ⟨F, far_of_stackRight hl hF, rfl, rfl, rfl, rfl⟩), hAB,
      fun n hn => by rw [hlegsP]; exact List.mem_append_right _ (hAx n hn), hlx, hAxnd, ?_, ?_, hV.of_ghost egl egp, ?_,
      htree, hloc, hBc, hM', mg_congr egl hMg, mn_congr egl hMn, hBn⟩
    · rw [hX', hfilt]
      rw [e₁] at hP'
      rw [← e₂] at hd
      have := Pushes.cons _ d _ _ β chd _ cud _ hb' hd hP'
      rw [cupBlock_withFar ps F β hpsF] at this
      simpa [List.append_assoc] using this
    · rw [hcu]; simp
    · intro n hn hm
      rw [egl] at hn
      rcases List.mem_append.mp hm with hm | hm
      · exact absurd hm (hnot n hn).1
      · exact hm


theorem near_count_stackLeft (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ))
    (h : ps.length = β.length) : nearFlat (stackLeft ps β) = nearFlat ps := nearFlat_stackLeft ps β h

/-- **The marked child before an unmarked rest**: a renaming of the last sides of the child is absorbed into the cup
block of the gap. -/
theorem rebuild_left_V {L : ℕ → Letter} {rng : ℕ → ℕ} {ps : StripStack} {β : List (List ℕ × List ℕ)} {d₀ : CTree}
    {chd : List CTree} {cud : List (Word × List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hD : DropRes L rng (stackLeft ps β) d₀ chd cud) {c' : CTree} {cs : CForest} {chR : List CTree}
    {cuR : List (Word × List ℕ × List ℕ)} (hR : Pushes (stackRight ps β) (.copy (.cons c' cs)) chR cuR)
    (hRn : (CTree.copy (.cons c' cs)).NoMarks)
    (hnd : (nearFlat ps ++ farFlat ps ++ (d₀.legs ++ (CForest.cons c' cs).legs) ++
      cupLegs (cud ++ cupBlock ps β :: cuR)).Nodup) :
    DropRes L rng ps (.copy (.cons d₀ (.cons c' cs))) (chd ++ chR) (cud ++ cupBlock ps β :: cuR) := by
  obtain ⟨q', c₁, M, M', c₂, As, Bs, Ax, Bx, Bn, hq, hAB, hAx, hlx, hAxnd, hP, hcu, hV, hgs, hgx, hgl, hBc, hM', hMg, hMn, hBn⟩ := hD
  have hl : ps.length = β.length := hb.length_eq
  set β₁ := (β.map Prod.fst).reverse.flatten with hβ₁
  set β₂ := (β.map Prod.snd).reverse.flatten with hβ₂
  set R := (CForest.cons c' cs).legs with hRdef
  have hcount : ∀ n, (nearFlat ps ++ farFlat ps ++ (d₀.legs ++ R) ++ cupLegs (cud ++ cupBlock ps β :: cuR)).count n
      = (nearFlat ps).count n + (farFlat ps).count n + d₀.legs.count n + R.count n + (cupLegs cud).count n +
        β₁.count n + β₂.count n + (cupLegs cuR).count n := by
    intro n
    simp only [List.count_append, cupLegs_append', cupLegs_cons', cupBlock, ← hβ₁, ← hβ₂]
    omega
  have hle : ∀ n, (nearFlat ps).count n + (farFlat ps).count n + d₀.legs.count n + R.count n +
      (cupLegs cud).count n + β₁.count n + β₂.count n + (cupLegs cuR).count n ≤ 1 := fun n => by
    rw [← hcount]; exact count_le_one_of_nodup hnd n
  have hchR : chR.filter (fun c => !c.isMarkChain) = chR := chains_noMarks hR hRn
  have egl : ghostLegs (chd ++ chR) = ghostLegs chd := by
    rw [ghostLegs_append, ghostLegs_nil_of hchR, List.append_nil]
  have egp : ∀ ℓ, ghostProd (chd ++ chR) ℓ = ghostProd chd ℓ := fun ℓ => by
    rw [ghostProd_append, ghostProd_one_of hchR, mul_one]
  have hfilt : (chd ++ chR).filter (fun c => !c.isMarkChain) = chd.filter (fun c => !c.isMarkChain) ++ chR := by
    rw [List.filter_append, hchR]
  have hgw : ∀ n ∈ ghostLegs chd,
      1 ≤ (nearFlat ps).count n + d₀.legs.count n + β₁.count n + (cupLegs cud).count n := by
    intro n hn
    have h := one_le_count_of_mem (hgl n hn)
    simp only [List.count_append, nearFlat_stackLeft ps β hl, farFlat_stackLeft ps β hl, ← hβ₁] at h
    omega
  have hnot : ∀ n ∈ ghostLegs chd, n ∉ farFlat ps ∧ n ∉ R ∧ n ∉ cupLegs cuR ∧ n ∉ β₂ := by
    intro n hn
    have h₁ := hgw n hn
    have h₂ := hle n
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := one_le_count_of_mem h
      omega
  have hAxs : ∀ n ∈ Ax, n ∈ d₀.legs := hAx
  have hRfix : (CForest.cons c' cs).mapLegs (renameLegs Ax Bx) = .cons c' cs :=
    CForest.mapLegs_fix_cv _ _ fun n hn => by
      refine renameLegs_of_not_mem _ fun h => ?_
      have h₁ := one_le_count_of_mem (hAxs n h)
      have h₂ := one_le_count_of_mem (show n ∈ R from hn)
      have := hle n
      omega
  have hX' : (CTree.copy (.cons d₀ (.cons c' cs))).mapLegs (renameLegs Ax Bx) =
      .copy (.cons (d₀.mapLegs (renameLegs Ax Bx)) (.cons c' cs)) := by
    have : (CForest.cons d₀ (.cons c' cs)).mapLegs (renameLegs Ax Bx) =
        .cons (d₀.mapLegs (renameLegs Ax Bx)) ((CForest.cons c' cs).mapLegs (renameLegs Ax Bx)) := rfl
    simp only [CTree.mapLegs, this, hRfix]
  have hlegsP : (CTree.copy (.cons d₀ (.cons c' cs))).legs = d₀.legs ++ R := rfl
  have hloc : ∀ n ∈ ghostLegs (chd ++ chR), n ∈ nearFlat ps ++ (CTree.copy (.cons d₀ (.cons c' cs))).legs ++
      farFlat ps ++ cupLegs (cud ++ cupBlock ps β :: cuR) := by
    intro n hn
    rw [egl] at hn
    refine List.count_pos_iff.mp ?_
    have := hgw n hn
    rw [hlegsP]
    simp only [List.count_append, cupLegs_append', cupLegs_cons', cupBlock, ← hβ₁, ← hβ₂]
    omega
  have htree : ∀ n ∈ ghostLegs (chd ++ chR), n ∈ (CTree.copy (.cons d₀ (.cons c' cs))).legs → n ∈ Ax := by
    intro n hn hm
    rw [egl] at hn
    rw [hlegsP, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hgx n hn hm
    · exact absurd hm (hnot n hn).2.1
  have hcupsd : ∀ n ∈ cupLegs cud, n ∈ cupLegs (cud ++ cupBlock ps β :: cuR) := fun n hn => by
    rw [cupLegs_append']
    exact List.mem_append_left _ hn
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨N, hN, rfl, rfl, rfl, rfl⟩ | ⟨F, hF, rfl, rfl, rfl, rfl⟩
  · -- the stack kept
    refine ⟨ps, c₁, M, M', c₂ ++ cupBlock ps β :: cuR, [], [], Ax, Bx, Bn, .inl ⟨rfl, rfl, rfl⟩, rfl,
      fun n hn => by rw [hlegsP]; exact List.mem_append_left _ (hAx n hn), hlx, hAxnd, ?_, ?_, hV.of_ghost egl egp,
      ?_, htree, hloc, hBc, hM', mg_congr egl hMg, mn_congr egl hMn, hBn⟩
    · rw [hX', hfilt]
      have := Pushes.cons ps _ c' cs β _ chR _ cuR hb hP hR
      simpa [List.append_assoc] using this
    · rw [hcu]; simp
    · intro n hn hm
      rw [egl] at hn
      rcases List.mem_append.mp hm with hm | hm
      · exact hgs n hn (by rw [nearFlat_stackLeft ps β hl]; exact List.mem_append_left _ hm)
      · exact absurd hm (hnot n hn).1
  · -- the first sides of the child renamed: the first sides of the stack renamed
    have hNl : (stackLeft ps β).length = N.length := hN.length_eq
    have hpsN : ps.length = N.length := by rw [← hNl, stackLeft_length_cv ps β hl]
    rw [← stackLeft_withNear ps N β hpsN hl] at hP
    rw [← stackRight_withNear ps N β hpsN] at hR
    rw [nearFlat_stackLeft ps β hl] at hAB hV hgs
    refine ⟨StripStack.withNear ps N, [], M, M', c₂ ++ cupBlock ps β :: cuR, nearFlat ps, N.flatten, Ax, Bx, Bn,
      .inr (.inl ⟨N, near_of_stackLeft hl hN, rfl, rfl, rfl, rfl⟩), hAB,
      fun n hn => by rw [hlegsP]; exact List.mem_append_left _ (hAx n hn), hlx, hAxnd, ?_, ?_, hV.of_ghost egl egp, ?_,
      htree, hloc, hBc, hM', mg_congr egl hMg, mn_congr egl hMn, hBn⟩
    · rw [hX', hfilt]
      have := Pushes.cons _ _ c' cs β _ chR _ cuR (hb_withNear hb hpsN) hP hR
      rw [cupBlock_withNear ps N β hpsN] at this
      simpa [List.append_assoc] using this
    · rw [hcu]; simp
    · intro n hn hm
      rw [egl] at hn
      rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · exact absurd hm (hnot n hn).1
  · -- the last sides of the child renamed: absorbed into the cup block of the gap
    have hFl : (stackLeft ps β).length = F.length := hF.length_eq
    have hβF : β.length = F.length := by rw [← hFl, stackLeft_length_cv ps β hl, hl]
    set β' := blockWithFst β F with hβ'
    rw [← stackLeft_blockWithFst ps β F hβF] at hP
    rw [← stackRight_blockWithFst ps β F hβF] at hR
    have hb' : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
        gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β' := hb_blockWithFst hb hF
    have hc1 : (cupBlock ps β').2.1 = F.reverse.flatten := by
      simp only [cupBlock, hβ', map_fst_blockWithFst β F hβF]
    have hc2 : (cupBlock ps β').2.2 = β₂ := by
      simp only [cupBlock, hβ', map_snd_blockWithFst β F hβF, ← hβ₂]
    have hAs : farFlat (stackLeft ps β) = β₁ := farFlat_stackLeft ps β hl
    rw [hAs] at hAB hV hgs
    have hAsnd : β₁.Nodup := List.nodup_iff_count_le_one.mpr fun n => by have := hle n; omega
    have hAsAx : ∀ n ∈ β₁, n ∉ Ax := by
      intro n hn hn'
      have h₁ := one_le_count_of_mem hn
      have h₂ := one_le_count_of_mem (hAxs n hn')
      have := hle n
      omega
    have hren : ∀ n, n ∉ β₁ → renameLegs (β₁ ++ Ax) (F.reverse.flatten ++ Bx) n = renameLegs Ax Bx n :=
      fun n hn => renameLegs_app_right hAB hn
    have hβ₂fix : β₂.map (renameLegs (β₁ ++ Ax) (F.reverse.flatten ++ Bx)) = β₂ :=
      map_fix_cv fun n hn => by
        have h₁ := one_le_count_of_mem hn
        have := hle n
        rw [hren n fun h => by have := one_le_count_of_mem h; omega]
        exact renameLegs_of_not_mem _ fun h => by have := one_le_count_of_mem (hAxs n h); omega
    have hβ₁ren : β₁.map (renameLegs (β₁ ++ Ax) (F.reverse.flatten ++ Bx)) = F.reverse.flatten := by
      rw [List.map_congr_left fun n hn => renameLegs_app_left (A₂ := Ax) (B₂ := Bx) hAB hn,
        map_renameLegs_self hAsnd hAB]
    refine ⟨ps, c₁, M ++ [cupBlock ps β], M' ++ [cupBlock ps β'], cuR, [], [], Ax, Bx, F.reverse.flatten ++ Bn,
      .inl ⟨rfl, rfl, rfl⟩, rfl, fun n hn => by rw [hlegsP]; exact List.mem_append_left _ (hAx n hn), hlx, hAxnd, ?_, ?_,
      ?_, ?_, htree, hloc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hX', hfilt]
      have := Pushes.cons ps _ c' cs β' _ chR _ cuR hb' hP hR
      simpa [List.append_assoc] using this
    · rw [hcu]; simp
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hV
      refine ⟨fun n hn => by rw [egl]; exact h₁ n (List.mem_append_right _ hn), by simpa using hlx,
        by simpa using (map_append_inj hAB h₃).2, fun ℓ G hran hG => ?_⟩
      rw [egl, sumVars_congr rng _ _ (fun ℓ₁ => ghostProd chd ℓ₁ * cupsVal M ℓ₁ * (joinVal β₁ β₂ ℓ₁ * G ℓ₁)) ℓ
        (fun ℓ₁ => by rw [egp, cupsVal_append', cupsVal_cons']; simp only [cupBlock, cupsVal, List.map_nil,
          List.prod_nil, ← hβ₁, ← hβ₂]; ring)]
      have hG' : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, (n ∉ ghostLegs chd ∨ n ∈ β₁ ++ Ax) → ℓ₁ n = ℓ₂ n) →
          joinVal β₁ β₂ ℓ₁ * G ℓ₁ = joinVal β₁ β₂ ℓ₂ * G ℓ₂ := by
        intro ℓ₁ ℓ₂ hl'
        congr 1
        · unfold joinVal
          rw [List.map_congr_left fun n hn => hl' n (.inr (List.mem_append_left _ hn)),
            List.map_congr_left fun n hn => hl' n (.inl fun hg => (hnot n hg).2.2.2 hn)]
        · refine hG ℓ₁ ℓ₂ fun n hn => hl' n ?_
          rw [egl] at hn
          simp only [List.nil_append] at hn
          rcases hn with hn | hn
          · exact .inl hn
          · exact .inr (List.mem_append_right _ hn)
      rw [h₄ ℓ _ (fun n hn => hran n (by simp only [List.mem_append, List.nil_append] at hn ⊢; tauto)) hG',
        cupsVal_append', cupsVal_cons', hc1, hc2, joinVal_map_cv, hβ₂fix, hβ₁ren]
      have hGG : G (ℓ ∘ renameLegs (β₁ ++ Ax) (F.reverse.flatten ++ Bx)) =
          G (ℓ ∘ renameLegs ([] ++ Ax) ([] ++ Bx)) := by
        refine hG _ _ fun n hn => ?_
        simp only [Function.comp, List.nil_append]
        by_cases hm : n ∈ β₁
        · exfalso
          rw [egl] at hn
          rcases hn with hn | hn
          · exact hn (h₁ n (List.mem_append_left _ hm))
          · exact hAsAx n hm (by simpa using hn)
        · rw [hren n hm]
      rw [hGG]
      simp only [cupsVal, List.map_nil, List.prod_nil]
      ring
    · intro n hn hm
      rw [egl] at hn
      rcases List.mem_append.mp hm with hm | hm
      · exfalso
        have h₁ := hgs n hn (by rw [nearFlat_stackLeft ps β hl]; exact List.mem_append_left _ hm)
        have h₂ := one_le_count_of_mem h₁
        have h₃ := one_le_count_of_mem hm
        have := hle n
        omega
      · exact absurd hm (hnot n hn).1
    · intro n hn
      have := hBc n (by simp only [List.mem_append, List.nil_append] at hn ⊢; tauto)
      rw [cupLegs_append']
      exact List.mem_append_left _ this
    · intro n hn
      rw [cupLegs_append', cupLegs_cons', hc1, hc2] at hn
      rw [cupLegs_append', cupLegs_cons']
      simp only [List.mem_append, cupLegs_nil_cv, List.not_mem_nil, or_false] at hn ⊢
      rcases hn with hn | hn | hn
      · exact .inl (hM' n hn)
      · exact .inl (hBc n (by simp [hn]))
      · exact .inr (.inr (by simpa [cupBlock, ← hβ₂] using hn))
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact mg_congr egl hMg y hy
      · rw [List.mem_singleton] at hy
        subst hy
        refine mg_of_fst (by simpa [cupBlock, ← hβ₁, ← hβ₂] using block_lengths_eq hb) fun n hn => ?_
        rw [egl]
        exact hV.1 n (List.mem_append_left _ (by simpa [cupBlock, ← hβ₁] using hn))
    · intro n hn hng
      rw [egl] at hng
      rw [cupLegs_append', cupLegs_cons'] at hn
      rw [cupLegs_append', cupLegs_cons', hc1, hc2]
      simp only [List.mem_append, cupLegs_nil_cv, List.not_mem_nil, or_false, List.nil_append] at hn ⊢
      rcases hn with hn | hn | hn
      · rcases hMn n hn hng with h | h
        · simp only [List.mem_append] at h
          tauto
        · exact .inr (.inl h)
      · exact absurd (hV.1 n (List.mem_append_left _ (by simpa [cupBlock, ← hβ₁] using hn))) hng
      · exact .inr (.inr (.inr (by simpa [cupBlock, ← hβ₂] using hn)))
    · intro n hn
      rw [cupLegs_append', cupLegs_cons', hc1]
      simp only [List.mem_append] at hn ⊢
      rcases hn with hn | hn
      · tauto
      · have := hBn n hn
        tauto


/-- A single child. -/
theorem rebuild_one_V {L : ℕ → Letter} {rng : ℕ → ℕ} {ps : StripStack} {c₀ : CTree} {ch : List CTree}
    {cu : List (Word × List ℕ × List ℕ)} (h : DropRes L rng ps c₀ ch cu) :
    DropRes L rng ps (.copy (.cons c₀ .nil)) ch cu := by
  obtain ⟨q', c₁, M, M', c₂, As, Bs, Ax, Bx, Bn, hq, hAB, hAx, hlx, hAxnd, hP, hcu, hV, hgs, hgx, hgl, hBc, hM', hMg, hMn, hBn⟩ := h
  have hlg : (CTree.copy (.cons c₀ .nil)).legs = c₀.legs := by simp [CTree.legs, CForest.legs]
  refine ⟨q', c₁, M, M', c₂, As, Bs, Ax, Bx, Bn, hq, hAB, fun n hn => by rw [hlg]; exact hAx n hn, hlx, hAxnd,
    .one _ _ _ _ hP, hcu, hV, hgs, fun n hn hm => hgx n hn (by rw [hlg] at hm; exact hm),
    fun n hn => by rw [hlg]; exact hgl n hn, hBc, hM', hMg, hMn, hBn⟩

theorem flatten_dropLast_cv {N : List (List ℕ)} (hN : N ≠ []) :
    N.flatten = N.dropLast.flatten ++ N.getLast?.getD [] := by
  conv_lhs => rw [← List.dropLast_append_getLast hN]
  rw [List.flatten_append, List.getLast?_eq_getLast hN]
  simp

theorem reverse_flatten_dropLast_cv {F : List (List ℕ)} (hF : F ≠ []) :
    F.reverse.flatten = F.getLast?.getD [] ++ F.dropLast.reverse.flatten := by
  conv_lhs => rw [← List.dropLast_append_getLast hF]
  rw [List.reverse_append, List.getLast?_eq_getLast hF]
  simp

/-- **A strip above the marks**: a renaming of a side of the strip in the stack becomes a renaming of the side of the
strip of the tree. -/
theorem rebuild_strip_V {L : ℕ → Letter} {rng : ℕ → ℕ} {ps : StripStack} {W : Word} {a b : List ℕ} {c₀ : CTree}
    {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)} (ha : a.length = W.length) (hb' : b.length = W.length)
    (hnd : (nearFlat ps ++ farFlat ps ++ (a ++ (c₀.legs ++ b)) ++ cupLegs cu).Nodup)
    (h : DropRes L rng (ps ++ [(W, a, b)]) c₀ ch cu) : DropRes L rng ps (.strip W a b c₀) ch cu := by
  obtain ⟨q', c₁, M, M', c₂, As, Bs, Ax, Bx, Bn, hq, hAB, hAx, hlx, hAxnd, hP, hcu, hV, hgs, hgx, hgl, hBc, hM', hMg, hMn, hBn⟩ := h
  have hle : ∀ n, (nearFlat ps).count n + (farFlat ps).count n + a.count n + c₀.legs.count n + b.count n +
      (cupLegs cu).count n ≤ 1 := fun n => by
    have := count_le_one_of_nodup hnd n
    simp only [List.count_append] at this
    omega
  have hlg : (CTree.strip W a b c₀).legs = a ++ (c₀.legs ++ b) := rfl
  have hnfa : nearFlat (ps ++ [(W, a, b)]) = nearFlat ps ++ a := nearFlat_append ps _
  have hffa : farFlat (ps ++ [(W, a, b)]) = b ++ farFlat ps := farFlat_append ps _
  rw [hnfa, hffa] at hgs hgl
  have hloc : ∀ n ∈ ghostLegs ch, n ∈ nearFlat ps ++ (CTree.strip W a b c₀).legs ++ farFlat ps ++ cupLegs cu := by
    intro n hn
    have h₁ := one_le_count_of_mem (hgl n hn)
    refine List.count_pos_iff.mp ?_
    rw [hlg]
    simp only [List.count_append] at h₁ ⊢
    omega
  have hAxc : ∀ n ∈ Ax, n ∈ c₀.legs := hAx
  have hfixa : ∀ n ∈ a, n ∉ Ax := fun n hn hn' => by
    have h₁ := one_le_count_of_mem hn; have h₂ := one_le_count_of_mem (hAxc n hn'); have := hle n; omega
  have hfixb : ∀ n ∈ b, n ∉ Ax := fun n hn hn' => by
    have h₁ := one_le_count_of_mem hn; have h₂ := one_le_count_of_mem (hAxc n hn'); have := hle n; omega
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨N, hN, rfl, rfl, rfl, rfl⟩ | ⟨F, hF, rfl, rfl, rfl, rfl⟩
  · -- the stack kept
    have hX : (CTree.strip W a b c₀).mapLegs (renameLegs Ax Bx) = .strip W a b (c₀.mapLegs (renameLegs Ax Bx)) := by
      simp only [CTree.mapLegs, map_fix_cv fun n hn => renameLegs_of_not_mem _ (hfixa n hn),
        map_fix_cv fun n hn => renameLegs_of_not_mem _ (hfixb n hn)]
    refine ⟨ps, c₁, M, M', c₂, [], [], Ax, Bx, Bn, .inl ⟨rfl, rfl, rfl⟩, rfl,
      fun n hn => by rw [hlg]; exact List.mem_append_right _ (List.mem_append_left _ (hAx n hn)), hlx, hAxnd,
      by rw [hX]; exact .strip _ _ _ _ _ _ _ hP, hcu, hV, ?_, ?_, hloc, hBc, hM', hMg, hMn, hBn⟩
    · intro n hn hm
      exact hgs n hn (by simp only [List.mem_append] at hm ⊢; tauto)
    · intro n hn hm
      rw [hlg] at hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact absurd (hgs n hn (by simp [hm])) List.not_mem_nil
      · exact hgx n hn hm
      · exact absurd (hgs n hn (by simp [hm])) List.not_mem_nil
  · -- the first sides renamed: the first side of the strip renamed
    rw [hnfa] at hAB hV hgs
    have hl : ps.length + 1 = N.length := by rw [← hN.length_eq]; simp
    have hNne : N ≠ [] := by rintro rfl; simp at hl
    rw [withNear_append ps (W, a, b) N hl] at hP
    obtain ⟨hN₁, hN₂⟩ := forall₂_append_split_cv ps hN
    set nl := N.getLast?.getD [] with hnl
    have hlen : a.length = nl.length := by rw [ha, hN₂]
    have hflat : N.flatten = N.dropLast.flatten ++ nl := flatten_dropLast_cv hNne
    have hand : a.Nodup := List.nodup_iff_count_le_one.mpr fun n => by have := hle n; omega
    have hren : ∀ n ∈ c₀.legs, renameLegs (a ++ Ax) (nl ++ Bx) n = renameLegs Ax Bx n := fun n hn =>
      renameLegs_app_right hlen fun h => by
        have h₁ := one_le_count_of_mem h; have h₂ := one_le_count_of_mem hn; have := hle n; omega
    have hX : (CTree.strip W a b c₀).mapLegs (renameLegs (a ++ Ax) (nl ++ Bx)) =
        .strip W nl b (c₀.mapLegs (renameLegs Ax Bx)) := by
      simp only [CTree.mapLegs]
      rw [List.map_congr_left fun n hn => renameLegs_app_left (A₂ := Ax) (B₂ := Bx) hlen hn,
        map_renameLegs_self hand hlen,
        map_fix_cv fun n hn => by
          rw [renameLegs_app_right hlen fun h => by
            have h₁ := one_le_count_of_mem h; have h₂ := one_le_count_of_mem hn; have := hle n; omega]
          exact renameLegs_of_not_mem _ (hfixb n hn),
        CTree.mapLegs_congr_cv _ _ c₀ hren]
    refine ⟨StripStack.withNear ps N.dropLast, [], M, M', c₂, nearFlat ps, N.dropLast.flatten, a ++ Ax, nl ++ Bx,
      Bn, .inr (.inl ⟨N.dropLast, hN₁, rfl, rfl, rfl, rfl⟩), ?_, ?_, by simp [hlen, hlx],
      List.nodup_append.mpr ⟨hand, hAxnd, fun n hn m hm e => by subst e; exact hfixa n hn hm⟩, ?_, hcu, ?_, ?_, ?_,
      hloc, ?_, hM', hMg, ?_, hBn⟩
    · have := hAB
      rw [List.length_append, hflat, List.length_append, hlen] at this
      omega
    · intro n hn
      rw [hlg]
      rcases List.mem_append.mp hn with hn | hn
      · exact List.mem_append_left _ hn
      · exact List.mem_append_right _ (List.mem_append_left _ (hAx n hn))
    · rw [hX]; exact .strip _ _ _ _ _ _ _ hP
    · rw [hflat, List.append_assoc, List.append_assoc] at hV
      exact hV
    · intro n hn hm
      have h₁ := hgs n hn (by simp only [List.mem_append] at hm ⊢; tauto)
      rcases List.mem_append.mp h₁ with h₁ | h₁
      · exact h₁
      · exfalso
        have h₂ := one_le_count_of_mem h₁
        have := hle n
        rcases List.mem_append.mp hm with hm | hm
        · have := one_le_count_of_mem hm; omega
        · have := one_le_count_of_mem hm; omega
    · intro n hn hm
      rw [hlg] at hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (hgx n hn hm)
      · exfalso
        have h₁ := hgs n hn (by simp [hm])
        have h₂ := one_le_count_of_mem hm
        have := hle n
        rcases List.mem_append.mp h₁ with h₁ | h₁
        · have := one_le_count_of_mem h₁; omega
        · have := one_le_count_of_mem h₁; omega
    · intro n hn
      refine hBc n ?_
      rw [hflat]
      simp only [List.mem_append] at hn ⊢
      tauto
    · intro n hn hng
      rcases hMn n hn hng with h | h
      · refine .inl ?_
        rw [hflat] at h
        simp only [List.mem_append] at h ⊢
        tauto
      · exact .inr h
  · -- the last sides renamed: the last side of the strip renamed
    rw [hffa] at hAB hV hgs
    have hl : ps.length + 1 = F.length := by rw [← hF.length_eq]; simp
    have hFne : F ≠ [] := by rintro rfl; simp at hl
    rw [withFar_append ps (W, a, b) F hl] at hP
    obtain ⟨hF₁, hF₂⟩ := forall₂_append_split_cv' ps hF
    set fl := F.getLast?.getD [] with hfl
    have hlen : b.length = fl.length := by rw [hb', hF₂]
    have hflat : F.reverse.flatten = fl ++ F.dropLast.reverse.flatten := reverse_flatten_dropLast_cv hFne
    have hbnd : b.Nodup := List.nodup_iff_count_le_one.mpr fun n => by have := hle n; omega
    have hren : ∀ n ∈ c₀.legs, renameLegs (b ++ Ax) (fl ++ Bx) n = renameLegs Ax Bx n := fun n hn =>
      renameLegs_app_right hlen fun h => by
        have h₁ := one_le_count_of_mem h; have h₂ := one_le_count_of_mem hn; have := hle n; omega
    have hX : (CTree.strip W a b c₀).mapLegs (renameLegs (b ++ Ax) (fl ++ Bx)) =
        .strip W a fl (c₀.mapLegs (renameLegs Ax Bx)) := by
      simp only [CTree.mapLegs]
      rw [List.map_congr_left fun n hn => renameLegs_app_left (A₂ := Ax) (B₂ := Bx) hlen hn,
        map_renameLegs_self hbnd hlen,
        map_fix_cv fun n hn => by
          rw [renameLegs_app_right hlen fun h => by
            have h₁ := one_le_count_of_mem h; have h₂ := one_le_count_of_mem hn; have := hle n; omega]
          exact renameLegs_of_not_mem _ (hfixa n hn),
        CTree.mapLegs_congr_cv _ _ c₀ hren]
    have hlb : b.length = fl.length := hlen
    have hlf : (farFlat ps).length = (F.dropLast.reverse.flatten).length := by
      have := hAB
      rw [List.length_append, hflat, List.length_append, hlen] at this
      omega
    refine ⟨StripStack.withFar ps F.dropLast, c₁, M, M', [], farFlat ps, F.dropLast.reverse.flatten, b ++ Ax,
      fl ++ Bx, Bn, .inr (.inr ⟨F.dropLast, hF₁, rfl, rfl, rfl, rfl⟩), hlf, ?_, by simp [hlen, hlx],
      List.nodup_append.mpr ⟨hbnd, hAxnd, fun n hn m hm e => by subst e; exact hfixb n hn hm⟩, ?_, hcu, ?_,
      ?_, ?_, hloc, ?_, hM', hMg, ?_, hBn⟩
    · intro n hn
      rw [hlg]
      rcases List.mem_append.mp hn with hn | hn
      · exact List.mem_append_right _ (List.mem_append_right _ hn)
      · exact List.mem_append_right _ (List.mem_append_left _ (hAx n hn))
    · rw [hX]; exact .strip _ _ _ _ _ _ _ hP
    · rw [hflat] at hV
      have hd : ∀ n ∈ b, n ∉ farFlat ps := fun n hn hn' => by
        have h₁ := one_le_count_of_mem hn; have h₂ := one_le_count_of_mem hn'; have := hle n; omega
      have := hV.swap hlb hlf hd
      rw [List.append_assoc, List.append_assoc] at this
      exact this
    · intro n hn hm
      have h₁ := hgs n hn (by simp only [List.mem_append] at hm ⊢; tauto)
      rcases List.mem_append.mp h₁ with h₁ | h₁
      · exfalso
        have h₂ := one_le_count_of_mem h₁
        have := hle n
        rcases List.mem_append.mp hm with hm | hm
        · have := one_le_count_of_mem hm; omega
        · have := one_le_count_of_mem hm; omega
      · exact h₁
    · intro n hn hm
      rw [hlg] at hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exfalso
        have h₁ := hgs n hn (by simp [hm])
        have h₂ := one_le_count_of_mem hm
        have := hle n
        rcases List.mem_append.mp h₁ with h₁ | h₁
        · have := one_le_count_of_mem h₁; omega
        · have := one_le_count_of_mem h₁; omega
      · exact List.mem_append_right _ (hgx n hn hm)
      · exact List.mem_append_left _ hm
    · intro n hn
      refine hBc n ?_
      rw [hflat]
      simp only [List.mem_append] at hn ⊢
      tauto
    · intro n hn hng
      rcases hMn n hn hng with h | h
      · refine .inl ?_
        rw [hflat] at h
        simp only [List.mem_append] at h ⊢
        tauto
      · exact .inr h

end SymPlGH.Decision.Even.Open
