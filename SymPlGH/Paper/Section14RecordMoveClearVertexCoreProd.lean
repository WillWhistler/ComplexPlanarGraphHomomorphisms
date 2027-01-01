module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreFaces

/-!
# The cups of a face after the clearing (proof of Theorem 14.10, `Clearing`)

The blocks inserted in a list are, up to order, the new members of the list (`Inserts.perm`); the cups of a sector
contribute the joins of their two sides (`Dec.prod_cups`), and the joins of the cups read in a face are the joins of
the cups of the sectors of the face (`prod_cups_sectors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The blocks inserted in a list are its new members**, up to order. -/
theorem Inserts.perm {ws : WordProgram} : ∀ {N₀ : List ℕ} {C : List ((ℕ × ℕ) × List ℕ)} {N : List ℕ},
    Inserts ws N₀ C N → N.Perm (N₀ ++ (C.map Prod.snd).flatten)
  | _, _, _, .nil N => by simp
  | _, _, _, .cons N₀ p P B C N _ _ h => by
    have ih := Inserts.perm h
    have e : (N₀.take p ++ B ++ N₀.drop p).Perm (N₀ ++ B) := by
      calc (N₀.take p ++ B ++ N₀.drop p).Perm (N₀.take p ++ (N₀.drop p ++ B)) := by
            rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
        _ = N₀ ++ B := by rw [← List.append_assoc, List.take_append_drop]
    refine ih.trans ?_
    simp only [List.map_cons, List.flatten_cons]
    rw [← List.append_assoc]
    exact e.append_right _

/-- The legs of the left sides of the cups of a run decomposition lie in its contour. -/
theorem Dec.yf_legs {ws : WordProgram} {g : Naming} : ∀ {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, Dec ws g pre s As cs →
    ∀ t ∈ cs, ∀ n ∈ t.2.1, n ∈ itemLegs (s.flatMap (tokLegs ws g))
  | _, _, _, _, .last _ _ _ _ _, t, ht, _, _ => by simp at ht
  | _, _, _, _, .gap pre A yf ys t o rest As cs ht _ _ _ hd, t', ht', n, hn => by
    rw [List.flatMap_append, Decision.Even.Open.itemLegs_append, List.mem_append]
    rcases List.mem_cons.mp ht' with rfl | ht'
    · left
      rw [ht, mem_itemLegs]
      exact List.mem_append_right _ (List.mem_map_of_mem hn)
    · right
      have := Dec.yf_legs hd t' ht' n hn
      rw [List.flatMap_cons, Decision.Even.Open.itemLegs_append]
      exact List.mem_append_right _ this

/-- The two sides of the cups of a run decomposition have one length. -/
theorem Dec.lengths {ws : WordProgram} {g : Naming} : ∀ {pre : List Decision.Even.Open.Item} {s : List CTok}
    {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)}, Dec ws g pre s As cs →
    ∀ t ∈ cs, (gapWord ws t.1).length = t.2.1.length ∧ t.2.2.length = t.2.1.length
  | _, _, _, _, .last _ _ _ _ _, t, ht => by simp at ht
  | _, _, _, _, .gap pre A yf ys t o rest As cs _ _ hw hys hd, t', ht' => by
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ⟨hw, hys⟩
    · exact Dec.lengths hd t' ht'

theorem joinVal_nil (ℓ : ℕ → ℕ) : joinVal [] [] ℓ = 1 := by simp [joinVal]

/-- **The cups of a sector contribute the joins of their sides.** -/
theorem Dec.prod_cups {ws : WordProgram} {g : Naming} (ℓ : ℕ → ℕ) : ∀ {pre : List Decision.Even.Open.Item}
    {s : List CTok} {As : List (List Decision.Even.Open.Item)} {cs : List (Option ℕ × List ℕ × List ℕ)},
    Dec ws g pre s As cs → ∀ n,
      (((secCups ws s n).zip (blocksOf cs)).map fun c => cupLen (ws.word c.1.2).length (c.2.map ℓ)).prod =
        (cs.map fun t => joinVal t.2.1 t.2.2 ℓ).prod
  | _, _, _, _, .last pre A t ht hng, n => by
    have hs : secCups ws t n = [] := by
      have := secCups_noGap ws g t [] n hng
      simpa [secCups] using this
    simp [hs, blocksOf]
  | _, _, _, _, .gap pre A yf ys t o rest As cs ht hng hw hys hd, n => by
    rw [secCups_noGap ws g t _ n hng]
    have ih := Dec.prod_cups ℓ hd (n + (itemLegs (t.flatMap (tokLegs ws g))).length)
    cases o with
    | none =>
      have hyf : yf = [] := List.length_eq_zero_iff.mp (by simpa [gapWord] using hw.symm)
      have hys' : ys = [] := List.length_eq_zero_iff.mp (by rw [hys, hyf]; rfl)
      subst hyf hys'
      simp only [secCups, blocksOf_none, List.map_cons, List.prod_cons, joinVal_nil, one_mul]
      exact ih
    | some P =>
      simp only [secCups, blocksOf_some, List.zip_cons_cons, List.map_cons, List.prod_cons]
      rw [ih]
      congr 1
      have hwP : (ws.word P).length = yf.length := hw
      rw [hwP]
      exact cupVal_join yf ys ℓ

theorem prod_map_ite_filter {α : Type} (p : α → Bool) (F : α → ℂ) : ∀ l : List α,
    (l.map fun a => if p a then F a else 1).prod = ((l.filter p).map F).prod
  | [] => rfl
  | a :: l => by
    have ih := prod_map_ite_filter p F l
    cases h : p a <;> simp [List.filter_cons, h, ih]

/-- The first leg of the left side of a cup is read in `N`. -/
def cupRead (N : List ℕ) (yf : List ℕ) : Bool := yf.head?.any fun y => decide (y ∈ N)

theorem cupsIn_eq (cu : List (Word × List ℕ × List ℕ)) (N : List ℕ) :
    cupsIn cu N = cu.filter fun y => cupRead N y.2.1 := rfl

/-- The joins of the cups read in `N`, from the gaps with their cups. -/
theorem prod_cupsIn_zip (ℓ : ℕ → ℕ) (N : List ℕ) : ∀ {gp : List (Option ℕ)} {cu : List (Word × List ℕ × List ℕ)},
    gp.length = cu.length →
    ((cupsIn cu N).map fun y => joinVal y.2.1 y.2.2 ℓ).prod =
      ((List.zipWith (fun o y => (o, y.2.1, y.2.2)) gp cu).map fun t =>
        if cupRead N t.2.1 then joinVal t.2.1 t.2.2 ℓ else 1).prod
  | [], [], _ => rfl
  | o :: gp, y :: cu, hl => by
    have ih := prod_cupsIn_zip ℓ N (gp := gp) (cu := cu) (by simpa using hl)
    rw [cupsIn_eq] at ih ⊢
    simp only [List.filter_cons, List.zipWith_cons_cons, List.map_cons, List.prod_cons]
    cases h : cupRead N y.2.1 <;> simp [ih]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem prod_flatten_map {α : Type} (F : α → ℂ) : ∀ L : List (List α),
    (L.flatten.map F).prod = (L.map fun l => (l.map F).prod).prod
  | [] => rfl
  | l :: L => by
    simp only [List.flatten_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      prod_flatten_map F L]

/-- **The joins of the cups read in a face are those of the sectors of the face**: when a cup of a sector with a
nonempty left side is read in `N` exactly when its sector is among the distinct sectors `J`, and a cup with an empty
left side has an empty right side. -/
theorem prod_cups_sectors (ℓ : ℕ → ℕ) (N : List ℕ)
    (Ls : List (List (List Decision.Even.Open.Item) × List (Option ℕ × List ℕ × List ℕ))) (J : List ℕ)
    (hJ : J.Nodup) (hJlt : ∀ j ∈ J, j < Ls.length)
    (hread : ∀ j (hj : j < Ls.length), ∀ t ∈ Ls[j].2, t.2.1 ≠ [] → (cupRead N t.2.1 = true ↔ j ∈ J))
    (hnil : ∀ p ∈ Ls, ∀ t ∈ p.2, t.2.1 = [] → t.2.2 = []) :
    ((Ls.map Prod.snd).flatten.map fun t => if cupRead N t.2.1 then joinVal t.2.1 t.2.2 ℓ else 1).prod =
      (J.map fun j => ((Ls.getD j ([], [])).2.map fun t => joinVal t.2.1 t.2.2 ℓ).prod).prod := by
  set F : ℕ → ℂ := fun j => ((Ls.getD j ([], [])).2.map fun t => joinVal t.2.1 t.2.2 ℓ).prod with hF
  have hL : Ls.map Prod.snd = (List.range Ls.length).map fun j => (Ls.getD j ([], [])).2 := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h₁)]
  rw [hL, prod_flatten_map, List.map_map]
  have hpt : ∀ j ∈ List.range Ls.length,
      (((Ls.getD j ([], [])).2.map fun t => if cupRead N t.2.1 then joinVal t.2.1 t.2.2 ℓ else 1).prod) =
        if decide (j ∈ J) then F j else 1 := by
    intro j hj
    have hj' : j < Ls.length := List.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ hj', hF]
    simp only [List.getD_eq_getElem _ _ hj']
    have hmem : Ls[j] ∈ Ls := List.getElem_mem hj'
    by_cases hjJ : j ∈ J
    · simp only [hjJ, decide_true, ↓reduceIte]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      by_cases hy : t.2.1 = []
      · rw [hy, hnil _ hmem t ht hy]
        simp [joinVal_nil]
      · rw [(hread j hj' t ht hy).mpr hjJ]
        rfl
    · simp only [hjJ, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine List.prod_eq_one fun c hc => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      by_cases hy : t.2.1 = []
      · rw [hy, hnil _ hmem t ht hy]
        simp [cupRead, joinVal_nil]
      · have : cupRead N t.2.1 = false := by
          cases h' : cupRead N t.2.1
          · rfl
          · exact absurd ((hread j hj' t ht hy).mp h') hjJ
        simp [this]
  refine Eq.trans (congrArg List.prod (List.map_congr_left hpt)) ?_
  rw [prod_map_ite_filter]
  refine List.Perm.prod_eq (List.Perm.map _ ?_)
  refine (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hJ).mpr fun j => ?_
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hJlt j h, h⟩⟩

end SymPlGH.Paper.Section14Record
