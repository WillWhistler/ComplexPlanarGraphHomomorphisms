module

public import SymPlGH.Even.Direct.GatherExit
public import SymPlGH.Even.Direct.GatherExitRows
public import SymPlGH.Even.Direct.White.WhiteBigonChordPlanar
public import SymPlGH.Even.Direct.TreePlanar

/-!
# The exit of a vacuum keeps the drawing plane

Theorem 14.10 and Lemma 14.23 (the wire of the vacuum crosses the gate at a passage vertex next to
the gap). The exit of a vacuum through the last strip of a stem keeps a plane drawing plane when
the owner of the wire reads the inner side of that strip and then the wire (`exitVac_isPlanar_owner`: the last strip, the
vacuum and the owner form the region), and when the owner reads a lead `u` of the white face and then the wire, the strip
on `u` being joined to the corner end of the stem by the COPY node of `x` read from the root of the strip and the corners
of the surviving `P` and the deleted `Q` (`exitVac_isPlanar_far`: the region holds that path too).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The labels of the names of a drawing in the rows of a region and the rest are names of the drawing. -/
theorem labels_names (m : Macro) (wf : m.WellFormed) {R X : List MacroVertex} (hn : m.2.2.Perm (R ++ X))
    {labR labX : List (List (ℕ × Bool))} (hR : labR.map (List.map Prod.fst) = R.map fun v => v.2.map Prod.fst)
    (hX : labX.map (List.map Prod.fst) = X.map fun v => v.2.map Prod.fst) :
    ∀ y ∈ (labR ++ labX).flatten, y.1 ∈ m.2.1.map Prod.fst := by
  intro y hy
  have hy' : y.1 ∈ ((labR ++ labX).map (List.map Prod.fst)).flatten := by
    rw [← List.map_flatten]; exact List.mem_map_of_mem hy
  rw [List.map_append, hR, hX, ← List.map_append] at hy'
  obtain ⟨l', hl', hyl⟩ := List.mem_flatten.mp hy'
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl'
  obtain ⟨q, hq, e⟩ := List.mem_map.mp hyl
  rw [← e]
  exact wf.ports v (hn.symm.subset hv) q hq

/-- The labels of the two new names of the exit, in mated pairs and distinct. -/
theorem exitFresh_ok {x r'' : ℕ} (xr'' : x ≠ r'') :
    (∀ y ∈ [(x,false),flipEnd' (x,false),(r'',false),flipEnd' (r'',false)],
      flipEnd' y ∈ [(x,false),flipEnd' (x,false),(r'',false),flipEnd' (r'',false)]) ∧
    [(x,false),flipEnd' (x,false),(r'',false),flipEnd' (r'',false)].Nodup := by
  refine ⟨fun y hy => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [flipEnd']
  · simp [flipEnd', xr'', Ne.symm xr'']

/-- **The exit next to its owner keeps the drawing plane** (Section 14): the owner of the wire reads the inner side
`y₁` of the last strip and then the wire `r`. -/
theorem exitVac_isPlanar_owner (m : Macro) (wf : m.WellFormed) (planar : m.toMap.IsPlanar) (s : Bool)
    (ℓ prev y₁ y₂ ω r x r'' : ℕ) (owner : MacroVertex) (Zn : List ℕ) (hown : owner.2.map Prod.fst = Zn ++ [y₁,r])
    (Xr : List MacroVertex) (hn : m.2.2.Perm (T.exitOld s ℓ prev y₁ y₂ ω r ++ owner :: Xr))
    (new : ∀ e ∈ [x,r''], e ∉ m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').toMap.IsPlanar := by
  set R := T.exitOld s ℓ prev y₁ y₂ ω r ++ [owner] with hRdef
  set R' := T.exitNew s ℓ prev y₁ y₂ ω r x r'' ++ [owner] with hR'def
  have hn₁ : m.2.2.Perm (R ++ Xr) := by simpa [hRdef, List.append_assoc] using hn
  have hn₂ : (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').2.2.Perm (R' ++ Xr) := by
    refine (Macro.replaceRegion_nodes m _ _ [] _ (owner :: Xr) hn).trans (List.perm_append_comm.trans ?_)
    rw [hR'def, List.append_assoc, List.singleton_append]
  refine Macro.isPlanar_of_regionSteps m _ wf R R' Xr hn₁ hn₂ ?_ planar
  intro labR labX hR hXl nd mate
  have nameIn := labels_names m wf hn₁ hR hXl
  have hR₁ : labR.map (List.map Prod.fst) = [[ℓ,y₁,prev,y₂],[r],Zn ++ [y₁,r]] := by
    rw [hR]; simp [hRdef, exitOld, stripNode, hown]
  obtain ⟨rS, l₁, rfl, hrS, h₁⟩ := List.map_eq_cons_iff.mp hR₁
  obtain ⟨rV, l₂, rfl, hrV, h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨rO, l₃, rfl, hrO, h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain rfl : l₃ = [] := List.map_eq_nil_iff.mp h₃
  obtain ⟨a₀, a₁, a₂, a₃, rfl, ha₀, ha₁, ha₂, ha₃⟩ := four_of_map_fst hrS
  obtain ⟨b₀, rfl, hb₀⟩ := List.map_eq_singleton_iff.mp hrV
  obtain ⟨Zl, rest, rfl, hZl, hrest⟩ := List.map_eq_append_iff.mp hrO
  obtain ⟨o₁, o₂, rfl, ho₁, ho₂⟩ := two_of_map_fst hrest
  have ndR : [[a₀,a₁,a₂,a₃],[b₀],Zl ++ [o₁,o₂]].flatten.Nodup := by
    have := nd
    rw [List.flatten_append] at this
    exact (List.nodup_append.mp this).1
  have f₁ : o₁ = flipEnd' a₁ := eq_flipEnd'_of_name (by rw [ho₁, ha₁])
    (ne_of_rows ndR (A := []) (r := [a₀,a₁,a₂,a₃]) (B := [[b₀]]) (s := Zl ++ [o₁,o₂]) (C := [])
      (by simp) (by simp) (by simp)).symm
  have f₂ : o₂ = flipEnd' b₀ := eq_flipEnd'_of_name (by rw [ho₂, hb₀])
    (ne_of_rows ndR (A := [[a₀,a₁,a₂,a₃]]) (r := [b₀]) (B := []) (s := Zl ++ [o₁,o₂]) (C := [])
      (by simp) (by simp) (by simp)).symm
  subst f₁ f₂
  obtain ⟨cInt', ndInt'⟩ := exitFresh_ok xr''
  have fresh : ∀ y ∈ [(x,false),flipEnd' (x,false),(r'',false),flipEnd' (r'',false)],
      ∀ z ∈ ([[a₀,a₁,a₂,a₃],[b₀],Zl ++ [flipEnd' a₁,flipEnd' b₀]] ++ labX).flatten, y.1 ≠ z.1 := by
    intro y hy z hz e
    have hz' := nameIn z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact new x (by simp) (by rw [show x = z.1 from e]; exact hz')
    · exact new x (by simp) (by rw [show x = z.1 from e]; exact hz')
    · exact new r'' (by simp) (by rw [show r'' = z.1 from e]; exact hz')
    · exact new r'' (by simp) (by rw [show r'' = z.1 from e]; exact hz')
  obtain ⟨nd', mate'⟩ := regionLabels_ok [[a₀,a₁,a₂,a₃],[b₀],Zl ++ [flipEnd' a₁,flipEnd' b₀]]
    [[(x,false),a₁,a₂,a₃],[a₀,b₀,flipEnd' (x,false),(r'',false)],[flipEnd' (r'',false)],
      Zl ++ [flipEnd' a₁,flipEnd' b₀]] labX ([a₀,a₁,a₂,a₃,b₀] ++ Zl ++ [flipEnd' a₁,flipEnd' b₀]) []
    [(x,false),flipEnd' (x,false),(r'',false),flipEnd' (r'',false)] (by simp)
    (by rw [List.perm_iff_count]; intro z; simp only [List.flatten_cons, List.flatten_nil, List.count_append,
      List.count_cons, List.count_nil, List.append_nil]; omega)
    nd mate (by simp) cInt' ndInt' fresh
  refine ⟨[[(x,false),a₁,a₂,a₃],[a₀,b₀,flipEnd' (x,false),(r'',false)],[flipEnd' (r'',false)],
      Zl ++ [flipEnd' a₁,flipEnd' b₀]], [a₂,a₃,a₀] ++ Zl, ?_, nd', mate',
    exitOwnerOld_steps flipEnd' a₀ a₁ a₂ a₃ b₀ Zl,
    exitOwnerNew_steps flipEnd' a₀ a₁ a₂ a₃ b₀ (x,false) (r'',false) Zl⟩
  simp [hR'def, exitNew, stripNode, hown, ha₀, ha₁, ha₂, ha₃, hb₀, hZl, flipEnd']

/-- **The exit far from its owner keeps the drawing plane** (Section 14): the owner of the wire reads a lead `u`
and then the wire `r`; the strip on `u`, read from the root `rx` of its stem, the COPY node of `x` read from `rx` and then
the leg `lx` of the surviving corner, that corner and the corner of the stem of the exit, joined by the host ribbon `hh`,
join `u` to the leg `ℓ` of the last strip. -/
theorem exitVac_isPlanar_far (m : Macro) (wf : m.WellFormed) (planar : m.toMap.IsPlanar) (s : Bool)
    (ℓ prev y₁ y₂ ω r x r'' : ℕ) (owner : MacroVertex) (uu : ℕ) (hown : owner.2.map Prod.fst = [uu,r])
    (legsX : List ℕ) {rx lx : ℕ} {LX : List ℕ} (ndX : legsX.Nodup) (rotX : legsX.IsRotated (rx :: lx :: LX))
    (lS e₁ lx₁ lProgram hh d lQ cc : ℕ) (Xr : List MacroVertex)
    (hn : m.2.2.Perm ([copyNode T.L legsX, stripNode lS rx e₁ uu lx₁, cornerNode lProgram lx hh d, cornerNode lQ ℓ cc hh] ++
      (T.exitOld s ℓ prev y₁ y₂ ω r ++ owner :: Xr)))
    (new : ∀ e ∈ [x,r''], e ∉ m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').toMap.IsPlanar := by
  set P := [copyNode T.L legsX, stripNode lS rx e₁ uu lx₁, cornerNode lProgram lx hh d, cornerNode lQ ℓ cc hh] with hP
  set R := P ++ (T.exitOld s ℓ prev y₁ y₂ ω r ++ [owner]) with hRdef
  set R' := P ++ (T.exitNew s ℓ prev y₁ y₂ ω r x r'' ++ [owner]) with hR'def
  have hn₁ : m.2.2.Perm (R ++ Xr) := by simpa [hRdef, List.append_assoc] using hn
  have hn₀ : m.2.2.Perm (T.exitOld s ℓ prev y₁ y₂ ω r ++ (P ++ owner :: Xr)) := hn.trans (by
    rw [List.perm_iff_count]; intro z; simp only [List.count_append, List.count_cons, List.count_nil]; omega)
  have hn₂ : (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').2.2.Perm (R' ++ Xr) :=
    (Macro.replaceRegion_nodes m _ _ [] _ (P ++ owner :: Xr) hn₀).trans (by
      rw [List.perm_iff_count]; intro z
      simp only [hR'def, List.count_append, List.count_cons, List.count_nil]; omega)
  refine Macro.isPlanar_of_regionSteps m _ wf R R' Xr hn₁ hn₂ ?_ planar
  intro labR labX hR hXl nd mate
  have nameIn := labels_names m wf hn₁ hR hXl
  have hR₁ : labR.map (List.map Prod.fst) = [legsX,[rx,e₁,lx₁,uu],[lx,hh,d],[ℓ,cc,hh],[ℓ,y₁,prev,y₂],[r],[uu,r]] := by
    rw [hR]; simp [hRdef, hP, exitOld, stripNode, cornerNode, copyNode, hown, Function.comp_def]
  obtain ⟨rX, l₁, rfl, hrX, h₁⟩ := List.map_eq_cons_iff.mp hR₁
  obtain ⟨rP, l₂, rfl, hr_p, h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨rC, l₃, rfl, hrC, h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨rD, l₄, rfl, hrD, h₄⟩ := List.map_eq_cons_iff.mp h₃
  obtain ⟨rS, l₅, rfl, hrS, h₅⟩ := List.map_eq_cons_iff.mp h₄
  obtain ⟨rV, l₆, rfl, hrV, h₆⟩ := List.map_eq_cons_iff.mp h₅
  obtain ⟨rO, l₇, rfl, hrO, h₇⟩ := List.map_eq_cons_iff.mp h₆
  obtain rfl : l₇ = [] := List.map_eq_nil_iff.mp h₇
  obtain ⟨s₀, s₁, s₂, s₃, rfl, hs₀, hs₁, hs₂, hs₃⟩ := four_of_map_fst hr_p
  obtain ⟨g₀, g₁, g₂, rfl, hg₀, hg₁, hg₂⟩ := three_of_map_fst hrC
  obtain ⟨d₀, d₁, d₂, rfl, hd₀, hd₁, hd₂⟩ := three_of_map_fst hrD
  obtain ⟨q₀, q₁, q₂, q₃, rfl, hq₀, hq₁, hq₂, hq₃⟩ := four_of_map_fst hrS
  obtain ⟨v₀, rfl, hv₀⟩ := List.map_eq_singleton_iff.mp hrV
  obtain ⟨o₀, o₁, rfl, ho₀, ho₁⟩ := two_of_map_fst hrO
  set rows := [rX,[s₀,s₁,s₂,s₃],[g₀,g₁,g₂],[d₀,d₁,d₂],[q₀,q₁,q₂,q₃],[v₀],[o₀,o₁]] with hrows
  have ndR : rows.flatten.Nodup := by
    have := nd
    rw [List.flatten_append] at this
    exact (List.nodup_append.mp this).1
  have ndXr : rX.Nodup := nodup_row ndR (A := []) (B := [[s₀,s₁,s₂,s₃],[g₀,g₁,g₂],[d₀,d₁,d₂],[q₀,q₁,q₂,q₃],[v₀],
    [o₀,o₁]]) rfl
  -- the COPY node of `x` read from the root of the strip on `u`
  obtain ⟨z₁, z₂, A, hz₁, hz₂, mz₁, mz₂, rXrot, -, -⟩ := copyRow_rotated ndXr hrX ndX rotX
  -- the two ends of the ribbons of the region
  have f₁ : s₀ = flipEnd' z₁ := eq_flipEnd'_of_name (by rw [hs₀, hz₁])
    (ne_of_rows ndR (A := []) (r := rX) (B := []) (s := [s₀,s₁,s₂,s₃])
      (C := [[g₀,g₁,g₂],[d₀,d₁,d₂],[q₀,q₁,q₂,q₃],[v₀],[o₀,o₁]]) rfl mz₁ (by simp)).symm
  have f₂ : g₀ = flipEnd' z₂ := eq_flipEnd'_of_name (by rw [hg₀, hz₂])
    (ne_of_rows ndR (A := []) (r := rX) (B := [[s₀,s₁,s₂,s₃]]) (s := [g₀,g₁,g₂])
      (C := [[d₀,d₁,d₂],[q₀,q₁,q₂,q₃],[v₀],[o₀,o₁]]) rfl mz₂ (by simp)).symm
  have f₃ : g₁ = flipEnd' d₂ := eq_flipEnd'_of_name (by rw [hg₁, hd₂])
    (ne_of_rows ndR (A := [rX,[s₀,s₁,s₂,s₃]]) (r := [g₀,g₁,g₂]) (B := []) (s := [d₀,d₁,d₂])
      (C := [[q₀,q₁,q₂,q₃],[v₀],[o₀,o₁]]) rfl (by simp) (by simp))
  have f₄ : q₀ = flipEnd' d₀ := eq_flipEnd'_of_name (by rw [hq₀, hd₀])
    (ne_of_rows ndR (A := [rX,[s₀,s₁,s₂,s₃],[g₀,g₁,g₂]]) (r := [d₀,d₁,d₂]) (B := []) (s := [q₀,q₁,q₂,q₃])
      (C := [[v₀],[o₀,o₁]]) rfl (by simp) (by simp)).symm
  have f₅ : o₀ = flipEnd' s₃ := eq_flipEnd'_of_name (by rw [ho₀, hs₃])
    (ne_of_rows ndR (A := [rX]) (r := [s₀,s₁,s₂,s₃]) (B := [[g₀,g₁,g₂],[d₀,d₁,d₂],[q₀,q₁,q₂,q₃],[v₀]])
      (s := [o₀,o₁]) (C := []) rfl (by simp) (by simp)).symm
  have f₆ : v₀ = flipEnd' o₁ := eq_flipEnd'_of_name (by rw [hv₀, ho₁])
    (ne_of_rows ndR (A := [rX,[s₀,s₁,s₂,s₃],[g₀,g₁,g₂],[d₀,d₁,d₂],[q₀,q₁,q₂,q₃]]) (r := [v₀]) (B := [])
      (s := [o₀,o₁]) (C := []) rfl (by simp) (by simp))
  subst f₁ f₂ f₃ f₄ f₅ f₆
  obtain ⟨cInt', ndInt'⟩ := exitFresh_ok xr''
  have fresh : ∀ y ∈ [(x,false),flipEnd' (x,false),(r'',false),flipEnd' (r'',false)],
      ∀ z ∈ ([rX,[flipEnd' z₁,s₁,s₂,s₃],[flipEnd' z₂,flipEnd' d₂,g₂],[d₀,d₁,d₂],[flipEnd' d₀,q₁,q₂,q₃],
        [flipEnd' o₁],[flipEnd' s₃,o₁]] ++ labX).flatten, y.1 ≠ z.1 := by
    intro y hy z hz e
    have hz' := nameIn z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact new x (by simp) (by rw [show x = z.1 from e]; exact hz')
    · exact new x (by simp) (by rw [show x = z.1 from e]; exact hz')
    · exact new r'' (by simp) (by rw [show r'' = z.1 from e]; exact hz')
    · exact new r'' (by simp) (by rw [show r'' = z.1 from e]; exact hz')
  obtain ⟨nd', mate'⟩ := regionLabels_ok
    [rX,[flipEnd' z₁,s₁,s₂,s₃],[flipEnd' z₂,flipEnd' d₂,g₂],[d₀,d₁,d₂],[flipEnd' d₀,q₁,q₂,q₃],[flipEnd' o₁],
      [flipEnd' s₃,o₁]]
    [rX,[flipEnd' z₁,s₁,s₂,s₃],[flipEnd' z₂,flipEnd' d₂,g₂],[d₀,d₁,d₂],[(x,false),q₁,q₂,q₃],
      [flipEnd' d₀,flipEnd' o₁,flipEnd' (x,false),(r'',false)],[flipEnd' (r'',false)],[flipEnd' s₃,o₁]] labX
    (rX ++ [flipEnd' z₁,s₁,s₂,s₃,flipEnd' z₂,flipEnd' d₂,g₂,d₀,d₁,d₂,flipEnd' d₀,q₁,q₂,q₃,flipEnd' o₁,
      flipEnd' s₃,o₁]) []
    [(x,false),flipEnd' (x,false),(r'',false),flipEnd' (r'',false)] (by simp)
    (by rw [List.perm_iff_count]; intro z; simp only [List.flatten_cons, List.flatten_nil, List.count_append,
      List.count_cons, List.count_nil, List.append_nil]; omega)
    nd mate (by simp) cInt' ndInt' fresh
  have hp : Function.Involutive flipEnd' := flipEnd'_flipEnd'
  refine ⟨[rX,[flipEnd' z₁,s₁,s₂,s₃],[flipEnd' z₂,flipEnd' d₂,g₂],[d₀,d₁,d₂],[(x,false),q₁,q₂,q₃],
      [flipEnd' d₀,flipEnd' o₁,flipEnd' (x,false),(r'',false)],[flipEnd' (r'',false)],[flipEnd' s₃,o₁]],
    [d₁,g₂] ++ A ++ [s₁,s₂,q₁,q₂,q₃], ?_, nd', mate',
    .rotate _ _ _ _ rXrot (exitFarOld_steps flipEnd' A),
    .rotate _ _ _ _ rXrot (exitFarNew_steps flipEnd' hp A)⟩
  simp [hR'def, hP, exitNew, stripNode, cornerNode, copyNode, hown, hrX, hs₁, hs₂, hs₃, hz₁, hz₂, hd₀, hd₁, hd₂,
    hg₂, hq₁, hq₂, hq₃, ho₁, flipEnd', Function.comp_def]

end ReplayTable

end SymPlGH.Record.Direct
