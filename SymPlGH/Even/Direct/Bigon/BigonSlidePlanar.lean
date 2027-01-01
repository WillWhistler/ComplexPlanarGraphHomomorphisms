module

public import SymPlGH.Even.Direct.Bigon.BigonStepPlanar
public import SymPlGH.Even.Direct.Bigon.BigonSweepJunction

/-!
# The plane slides keep the drawing plane

See Lemmas 14.9 and 14.23. A plane slide replaces the COPY node of the
vertex, the strip of the corner `A`, the two corners and the corner of the leaf; the decoder and the old strips of the
leaf stay. On the port label rows the old nodes contract along `h_mid`, `ℓ_A`, `n_A` and `r_B` to one row; the new nodes
contract along `g`, `b₀`, `y_m`, `ℓ_A` and `n_A` to the same row with a loop on `r_B`, which closes an empty face
(`slideAfter_rows`, `slideAfterPlane_isPlanar`). The renaming of `b₀` and `bin` that ends the slide keeps the drawing
plane.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

/-- Renaming by a transposition twice gives the drawing back. -/
theorem Macro.rename_swap_swap (m : Macro) (a b : ℕ) :
    (m.rename (Equiv.swap a b)).rename (Equiv.swap a b) = m := by
  obtain ⟨w,r,v⟩ := m
  simp [Macro.rename,renameNode,List.map_map,Function.comp_def,Equiv.swap_apply_self]

set_option maxHeartbeats 500000 in
/-- **The rows of the plane slide after the corner of `A`** (Lemmas 14.9 and 14.23): labels of the
old nodes (the COPY node,
the strip of `A`, the corner of `B`, the corner of `A`, the corner of the leaf) give labels of the new nodes (the COPY
node, the cut strip of `A`, the corner of `A`, the new strip of the leaf, the corner of the leaf, the corner of `B`)
such that both reduce to the same row. -/
theorem slideAfter_rows (others : List ℕ) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g lIn : ℕ)
    (labR labX : List (List (ℕ × Bool)))
    (hR : labR.map (List.map Prod.fst) =
      [nA :: rB :: others,[ℓA,y₁,nA,y₂],[rB,bin,bout],[ℓA,hin,hmid],[lIn,hmid,hout]])
    (ndL : (labR ++ labX).flatten.Nodup) (mate : LabelsMated (labR ++ labX))
    (notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ rB ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid)
    (freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ b₀ ∧ y.1 ≠ g)
    (ndI : [nA,rB,ℓA,ym,g,b₀].Nodup)
    (inner : ∀ n ∈ others ++ [y₂,hin,hout,lIn,y₁,bin,bout], n ≠ nA ∧ n ≠ rB ∧ n ≠ ℓA) :
    ∃ (labR' : List (List (ℕ × Bool))) (B : List (ℕ × Bool)),
      labR'.map (List.map Prod.fst) =
        [nA :: rB :: others,[ℓA,ym,nA,y₂],[ℓA,hin,hout],[lIn,y₁,g,ym],[g,bin,b₀],[rB,b₀,bout]] ∧
      (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) ∧
      LabelSteps flipEnd' labR [B] ∧ LabelSteps flipEnd' labR' [B] := by
  -- the labels of the old rows
  obtain ⟨Cr,l₁,rfl,eC,h₁⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨Sr,l₂,rfl,eS,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨Kr,l₃,rfl,eK,h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨Ar,l₄,rfl,eA,h₄⟩ := List.map_eq_cons_iff.mp h₃
  obtain ⟨Lr,l₅,rfl,eL,h₅⟩ := List.map_eq_cons_iff.mp h₄
  obtain rfl : l₅ = [] := List.map_eq_nil_iff.mp h₅
  obtain ⟨cN,cR,os,rfl,ecN,ecR,eos⟩ : ∃ cN cR os, Cr = cN :: cR :: os ∧ cN.1 = nA ∧ cR.1 = rB ∧
      os.map Prod.fst = others := by
    match Cr, eC with
    | cN :: cR :: os, h =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨cN,cR,os,rfl,h.1,h.2.1,h.2.2⟩
  obtain ⟨sℓ,s₁,sN,s₂,rfl,esℓ,es₁,esN,es₂⟩ : ∃ sℓ s₁ sN s₂ : ℕ × Bool, Sr = [sℓ,s₁,sN,s₂] ∧ sℓ.1 = ℓA ∧ s₁.1 = y₁ ∧
      sN.1 = nA ∧ s₂.1 = y₂ := by
    match Sr, eS with
    | [sℓ,s₁,sN,s₂], h =>
        simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
        exact ⟨sℓ,s₁,sN,s₂,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  obtain ⟨kR,kbi,kbo,rfl,ekR,ekbi,ekbo⟩ := three_of_map_fst eK
  obtain ⟨aℓ,ahi,ahm,rfl,eaℓ,eahi,eahm⟩ := three_of_map_fst eA
  obtain ⟨lI,lhm,lho,rfl,elI,elhm,elho⟩ := three_of_map_fst eL
  -- distinct labels in the old rows, so the two ends of each inner ribbon are mates
  have ndR : (cN :: cR :: os ++ ([sℓ,s₁,sN,s₂] ++ ([kR,kbi,kbo] ++ ([aℓ,ahi,ahm] ++ [lI,lhm,lho])))).Nodup := by
    have h := ndL
    rw [List.flatten_append] at h
    simpa using (List.nodup_append.mp h).1
  have dC := List.disjoint_of_nodup_append ndR
  have ndS := (List.nodup_append.mp ndR).2.1
  have dS := List.disjoint_of_nodup_append ndS
  have ndK := (List.nodup_append.mp ndS).2.1
  have dK := List.disjoint_of_nodup_append ndK
  have ndA := (List.nodup_append.mp ndK).2.1
  have dA := List.disjoint_of_nodup_append ndA
  have fsN : sN = flipEnd' cN := eq_flipEnd'_of_name (by rw [esN,ecN]) fun e =>
    dC (show cN ∈ cN :: cR :: os by simp) (by rw [← e]; simp)
  have fkR : kR = flipEnd' cR := eq_flipEnd'_of_name (by rw [ekR,ecR]) fun e =>
    dC (show cR ∈ cN :: cR :: os by simp) (by rw [← e]; simp)
  have faℓ : aℓ = flipEnd' sℓ := eq_flipEnd'_of_name (by rw [eaℓ,esℓ]) fun e =>
    dS (show sℓ ∈ [sℓ,s₁,sN,s₂] by simp) (by rw [← e]; simp)
  have flhm : lhm = flipEnd' ahm := eq_flipEnd'_of_name (by rw [elhm,eahm]) fun e =>
    dA (show ahm ∈ [aℓ,ahi,ahm] by simp) (by rw [← e]; simp)
  subst fsN fkR faℓ flhm
  -- the new labels: the boundary kept, the inner ribbons fresh
  refine ⟨[(nA,false) :: (rB,false) :: os,[(ℓA,false),(ym,false),(nA,true),s₂],[(ℓA,true),ahi,lho],
    [lI,s₁,(g,false),(ym,true)],[(g,true),kbi,(b₀,false)],[(rB,true),(b₀,true),kbo]],
    os ++ [s₂,ahi,lho,lI,s₁,kbi,kbo],?_,?_⟩
  · simp [eos,es₂,eahi,elho,elI,es₁,ekbi,ekbo]
  have ok := regionLabels_ok' _ [[(nA,false),(rB,false)] ++ os,[(ℓA,false),(ym,false),(nA,true),s₂],
    [(ℓA,true),ahi,lho],[lI,s₁,(g,false),(ym,true)],[(g,true),kbi,(b₀,false)],[(rB,true),(b₀,true),kbo]] labX
    (os ++ [s₂,ahi,lho,lI,s₁,kbi,kbo]) [cN,flipEnd' cN,cR,flipEnd' cR,sℓ,flipEnd' sℓ,ahm,flipEnd' ahm]
    [(nA,false),(nA,true),(rB,false),(rB,true),(ℓA,false),(ℓA,true),(ym,false),(ym,true),(g,false),(g,true),
      (b₀,false),(b₀,true)]
    (by
      rw [List.perm_iff_count]; intro z
      simp only [List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
        List.append_nil,List.cons_append,List.nil_append]
      omega)
    (by
      rw [List.perm_iff_count]; intro z
      simp only [List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
        List.append_nil,List.cons_append,List.nil_append]
      omega)
    ndL mate
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'])
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,
        List.nodup_cons,Prod.mk.injEq] at ndI ⊢
      (first | (clear * -; tauto) | tauto))
    (by
      intro x hx y hy e
      have hxn : x.1 = nA ∨ x.1 = rB ∨ x.1 = ℓA ∨ x.1 = ym ∨ x.1 = g ∨ x.1 = b₀ := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases List.mem_append.mp hy with hy | hy
      · -- a boundary label: an old name, not an inner one and not a fresh one
        have hyn : y.1 ∈ others ++ [y₂,hin,hout,lIn,y₁,bin,bout] := by
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ (by rw [← eos]; exact List.mem_map_of_mem hy)
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [es₂,eahi,elho,elI,es₁,ekbi,ekbo]
        have yR : y ∈ ([cN :: cR :: os,[sℓ,s₁,flipEnd' cN,s₂],[flipEnd' cR,kbi,kbo],[flipEnd' sℓ,ahi,ahm],
            [lI,flipEnd' ahm,lho]] ++ labX).flatten := by
          rcases List.mem_append.mp hy with hy | hy
          · simp [hy]
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        obtain ⟨i₁,i₂,i₃⟩ := inner _ hyn
        obtain ⟨f₁,f₂,f₃⟩ := freshL _ yR
        rcases hxn with h | h | h | h | h | h <;> rw [h] at e
        · exact i₁ e.symm
        · exact i₂ e.symm
        · exact i₃ e.symm
        · exact f₁ e.symm
        · exact f₃ e.symm
        · exact f₂ e.symm
      · -- an outside label: not an inner name, not a fresh one
        obtain ⟨o₁,o₂,o₃,-⟩ := notX y hy
        obtain ⟨f₁,f₂,f₃⟩ := freshL y (List.mem_flatten.mpr (by
          obtain ⟨row,hrow,hy'⟩ := List.mem_flatten.mp hy
          exact ⟨row,List.mem_append_right _ hrow,hy'⟩))
        rcases hxn with h | h | h | h | h | h <;> rw [h] at e
        · exact o₁ e.symm
        · exact o₂ e.symm
        · exact o₃ e.symm
        · exact f₁ e.symm
        · exact f₃ e.symm
        · exact f₂ e.symm)
  refine ⟨by simpa using ok.1,by simpa using ok.2,?_,?_⟩
  · -- the old rows: `h_mid`, `ℓ_A`, `n_A`, `r_B`
    refine .perm _ [[flipEnd' sℓ,ahi,ahm],[lI,flipEnd' ahm,lho],cN :: cR :: os,[sℓ,s₁,flipEnd' cN,s₂],
      [flipEnd' cR,kbi,kbo]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [ahm,flipEnd' sℓ,ahi] _ _ ⟨2,rfl⟩ ?_
    refine .perm _ [[lI,flipEnd' ahm,lho],[ahm,flipEnd' sℓ,ahi],cN :: cR :: os,[sℓ,s₁,flipEnd' cN,s₂],
      [flipEnd' cR,kbi,kbo]] _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ [flipEnd' ahm,lho,lI] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [[ahm,flipEnd' sℓ,ahi],[flipEnd' ahm,lho,lI],cN :: cR :: os,[sℓ,s₁,flipEnd' cN,s₂],
      [flipEnd' cR,kbi,kbo]] _ (List.Perm.swap _ _ _) ?_
    refine .contract ahm [flipEnd' sℓ,ahi] [lho,lI] _ _ ?_
    refine .perm _ [[sℓ,s₁,flipEnd' cN,s₂],[flipEnd' sℓ,ahi,lho,lI],cN :: cR :: os,[flipEnd' cR,kbi,kbo]] _
      (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .contract sℓ [s₁,flipEnd' cN,s₂] [ahi,lho,lI] _ _ ?_
    refine .rotate _ [flipEnd' cN,s₂,ahi,lho,lI,s₁] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [cN :: cR :: os,[flipEnd' cN,s₂,ahi,lho,lI,s₁],[flipEnd' cR,kbi,kbo]] _
      (List.Perm.swap _ _ _) ?_
    refine .contract cN (cR :: os) [s₂,ahi,lho,lI,s₁] _ _ ?_
    refine .contract cR (os ++ [s₂,ahi,lho,lI,s₁]) [kbi,kbo] [] _ ?_
    exact .rotate _ _ _ _ ⟨0,by simp⟩ (.refl _)
  · -- the new rows: `g`, `b₀`, `y_m`, `ℓ_A`, `n_A`, then the loop `r_B`
    refine .perm _ [[lI,s₁,(g,false),(ym,true)],[(g,true),kbi,(b₀,false)],(nA,false) :: (rB,false) :: os,
      [(ℓA,false),(ym,false),(nA,true),s₂],[(ℓA,true),ahi,lho],[(rB,true),(b₀,true),kbo]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(g,false),(ym,true),lI,s₁] _ _ ⟨2,rfl⟩ ?_
    refine .contract (g,false) [(ym,true),lI,s₁] [kbi,(b₀,false)] _ _ ?_
    refine .rotate _ [(b₀,false),(ym,true),lI,s₁,kbi] _ _ ⟨4,rfl⟩ ?_
    refine .perm _ [[(rB,true),(b₀,true),kbo],[(b₀,false),(ym,true),lI,s₁,kbi],(nA,false) :: (rB,false) :: os,
      [(ℓA,false),(ym,false),(nA,true),s₂],[(ℓA,true),ahi,lho]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(b₀,true),kbo,(rB,true)] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [[(b₀,false),(ym,true),lI,s₁,kbi],[(b₀,true),kbo,(rB,true)],(nA,false) :: (rB,false) :: os,
      [(ℓA,false),(ym,false),(nA,true),s₂],[(ℓA,true),ahi,lho]] _ (List.Perm.swap _ _ _) ?_
    refine .contract (b₀,false) [(ym,true),lI,s₁,kbi] [kbo,(rB,true)] _ _ ?_
    refine .perm _ [[(ℓA,false),(ym,false),(nA,true),s₂],[(ym,true),lI,s₁,kbi,kbo,(rB,true)],
      (nA,false) :: (rB,false) :: os,[(ℓA,true),ahi,lho]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(ym,false),(nA,true),s₂,(ℓA,false)] _ _ ⟨1,rfl⟩ ?_
    refine .contract (ym,false) [(nA,true),s₂,(ℓA,false)] [lI,s₁,kbi,kbo,(rB,true)] _ _ ?_
    refine .rotate _ [(ℓA,false),lI,s₁,kbi,kbo,(rB,true),(nA,true),s₂] _ _ ⟨2,rfl⟩ ?_
    refine .perm _ [[(ℓA,false),lI,s₁,kbi,kbo,(rB,true),(nA,true),s₂],[(ℓA,true),ahi,lho],
      (nA,false) :: (rB,false) :: os] _ (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
    refine .contract (ℓA,false) [lI,s₁,kbi,kbo,(rB,true),(nA,true),s₂] [ahi,lho] _ _ ?_
    refine .rotate _ [(nA,true),s₂,ahi,lho,lI,s₁,kbi,kbo,(rB,true)] _ _ ⟨5,rfl⟩ ?_
    refine .perm _ [(nA,false) :: (rB,false) :: os,[(nA,true),s₂,ahi,lho,lI,s₁,kbi,kbo,(rB,true)]] _
      (List.Perm.swap _ _ _) ?_
    refine .contract (nA,false) ((rB,false) :: os) [s₂,ahi,lho,lI,s₁,kbi,kbo,(rB,true)] [] _ ?_
    refine .rotate _ ((rB,true) :: (rB,false) :: (os ++ [s₂,ahi,lho,lI,s₁,kbi,kbo])) _ _ ?_
      (.loop (rB,true) (os ++ [s₂,ahi,lho,lI,s₁,kbi,kbo]) [] _ (.refl _))
    have e : ((rB,false) :: os) ++ [s₂,ahi,lho,lI,s₁,kbi,kbo,(rB,true)] =
        ((rB,false) :: (os ++ [s₂,ahi,lho,lI,s₁,kbi,kbo])) ++ [(rB,true)] := by simp
    rw [e]
    exact List.isRotated_append

set_option maxHeartbeats 500000 in
/-- **The rows of the plane slide before the corner of `A`** (Lemmas 14.9 and 14.23): labels of the old nodes (the COPY
node, the strip of `A`, the corner of `B`, the corner of the leaf, the corner of `A`) give labels of the new nodes (the
COPY node, the cut strip of `A`, the corner of `A`, the corner of `B`, the new strip of the leaf, the corner of the
leaf) such that both reduce to the same row. -/
theorem slideBefore_rows (others : List ℕ) (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g lIn : ℕ)
    (labR labX : List (List (ℕ × Bool)))
    (hR : labR.map (List.map Prod.fst) =
      [nA :: (others ++ [rB]),[ℓA,y₁,nA,y₂],[rB,bin,bout],[lIn,hin,hmid],[ℓA,hmid,hout]])
    (ndL : (labR ++ labX).flatten.Nodup) (mate : LabelsMated (labR ++ labX))
    (notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ rB ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid)
    (freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ b₀ ∧ y.1 ≠ g)
    (ndI : [nA,rB,ℓA,ym,g,b₀].Nodup)
    (inner : ∀ n ∈ others ++ [y₂,lIn,hin,hout,y₁,bin,bout], n ≠ nA ∧ n ≠ rB ∧ n ≠ ℓA) :
    ∃ (labR' : List (List (ℕ × Bool))) (B : List (ℕ × Bool)),
      labR'.map (List.map Prod.fst) =
        [nA :: (others ++ [rB]),[ℓA,y₁,nA,ym],[ℓA,hin,hout],[rB,bin,b₀],[lIn,ym,g,y₂],[g,b₀,bout]] ∧
      (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) ∧
      LabelSteps flipEnd' labR [B] ∧ LabelSteps flipEnd' labR' [B] := by
  -- the labels of the old rows
  obtain ⟨Cr,l₁,rfl,eC,h₁⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨Sr,l₂,rfl,eS,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨Kr,l₃,rfl,eK,h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨Lr,l₄,rfl,eL,h₄⟩ := List.map_eq_cons_iff.mp h₃
  obtain ⟨Ar,l₅,rfl,eA,h₅⟩ := List.map_eq_cons_iff.mp h₄
  obtain rfl : l₅ = [] := List.map_eq_nil_iff.mp h₅
  obtain ⟨cN,os,cR,rfl,ecN,eos,ecR⟩ : ∃ cN os cR, Cr = cN :: (os ++ [cR]) ∧ cN.1 = nA ∧
      os.map Prod.fst = others ∧ cR.1 = rB := by
    match Cr, eC with
    | cN :: rest, h =>
        simp only [List.map_cons,List.cons.injEq] at h
        obtain ⟨os,l,rfl,hos,hl⟩ := List.map_eq_append_iff.mp h.2
        obtain ⟨cR,l',rfl,hcR,hl'⟩ := List.map_eq_cons_iff.mp hl
        obtain rfl : l' = [] := List.map_eq_nil_iff.mp hl'
        exact ⟨cN,os,cR,rfl,h.1,hos,hcR⟩
  obtain ⟨sℓ,s₁,sN,s₂,rfl,esℓ,es₁,esN,es₂⟩ : ∃ sℓ s₁ sN s₂ : ℕ × Bool, Sr = [sℓ,s₁,sN,s₂] ∧ sℓ.1 = ℓA ∧ s₁.1 = y₁ ∧
      sN.1 = nA ∧ s₂.1 = y₂ := by
    match Sr, eS with
    | [sℓ,s₁,sN,s₂], h =>
        simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
        exact ⟨sℓ,s₁,sN,s₂,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  obtain ⟨kR,kbi,kbo,rfl,ekR,ekbi,ekbo⟩ := three_of_map_fst eK
  obtain ⟨lI,lhi,lhm,rfl,elI,elhi,elhm⟩ := three_of_map_fst eL
  obtain ⟨aℓ,ahm,aho,rfl,eaℓ,eahm,eaho⟩ := three_of_map_fst eA
  -- distinct labels in the old rows, so the two ends of each inner ribbon are mates
  have ndR : (cN :: (os ++ [cR]) ++ ([sℓ,s₁,sN,s₂] ++ ([kR,kbi,kbo] ++ ([lI,lhi,lhm] ++ [aℓ,ahm,aho])))).Nodup := by
    have h := ndL
    rw [List.flatten_append] at h
    simpa using (List.nodup_append.mp h).1
  have dC := List.disjoint_of_nodup_append ndR
  have ndS := (List.nodup_append.mp ndR).2.1
  have dS := List.disjoint_of_nodup_append ndS
  have ndK := (List.nodup_append.mp ndS).2.1
  have ndL' := (List.nodup_append.mp ndK).2.1
  have dL := List.disjoint_of_nodup_append ndL'
  have fsN : sN = flipEnd' cN := eq_flipEnd'_of_name (by rw [esN,ecN]) fun e =>
    dC (show cN ∈ cN :: (os ++ [cR]) by simp) (by rw [← e]; simp)
  have fkR : kR = flipEnd' cR := eq_flipEnd'_of_name (by rw [ekR,ecR]) fun e =>
    dC (show cR ∈ cN :: (os ++ [cR]) by simp) (by rw [← e]; simp)
  have faℓ : aℓ = flipEnd' sℓ := eq_flipEnd'_of_name (by rw [eaℓ,esℓ]) fun e =>
    dS (show sℓ ∈ [sℓ,s₁,sN,s₂] by simp) (by rw [← e]; simp)
  have fahm : ahm = flipEnd' lhm := eq_flipEnd'_of_name (by rw [eahm,elhm]) fun e =>
    dL (show lhm ∈ [lI,lhi,lhm] by simp) (by rw [← e]; simp)
  subst fsN fkR faℓ fahm
  -- the new labels: the boundary kept, the inner ribbons fresh
  refine ⟨[(nA,false) :: (os ++ [(rB,false)]),[(ℓA,false),s₁,(nA,true),(ym,false)],[(ℓA,true),lhi,aho],
    [(rB,true),kbi,(b₀,false)],[lI,(ym,true),(g,false),s₂],[(g,true),(b₀,true),kbo]],
    [s₂,lI,lhi,aho,s₁] ++ (os ++ [kbi,kbo]),?_,?_⟩
  · simp [eos,es₁,es₂,elhi,eaho,elI,ekbi,ekbo]
  have ok := regionLabels_ok' _ [(nA,false) :: (os ++ [(rB,false)]),[(ℓA,false),s₁,(nA,true),(ym,false)],
    [(ℓA,true),lhi,aho],[(rB,true),kbi,(b₀,false)],[lI,(ym,true),(g,false),s₂],[(g,true),(b₀,true),kbo]] labX
    ([s₂,lI,lhi,aho,s₁] ++ (os ++ [kbi,kbo])) [cN,flipEnd' cN,cR,flipEnd' cR,sℓ,flipEnd' sℓ,lhm,flipEnd' lhm]
    [(nA,false),(nA,true),(rB,false),(rB,true),(ℓA,false),(ℓA,true),(ym,false),(ym,true),(g,false),(g,true),
      (b₀,false),(b₀,true)]
    (by
      rw [List.perm_iff_count]; intro z
      simp only [List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
        List.append_nil,List.cons_append,List.nil_append]
      omega)
    (by
      rw [List.perm_iff_count]; intro z
      simp only [List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
        List.append_nil,List.cons_append,List.nil_append]
      omega)
    ndL mate
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'])
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,
        List.nodup_cons,Prod.mk.injEq] at ndI ⊢
      (first | (clear * -; tauto) | tauto))
    (by
      intro x hx y hy e
      have hxn : x.1 = nA ∨ x.1 = rB ∨ x.1 = ℓA ∨ x.1 = ym ∨ x.1 = g ∨ x.1 = b₀ := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases List.mem_append.mp hy with hy | hy
      · -- a boundary label: an old name, not an inner one and not a fresh one
        have hyn : y.1 ∈ others ++ [y₂,lIn,hin,hout,y₁,bin,bout] := by
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with (rfl | rfl | rfl | rfl | rfl) | hy | rfl | rfl
          · simp [es₂]
          · simp [elI]
          · simp [elhi]
          · simp [eaho]
          · simp [es₁]
          · exact List.mem_append_left _ (by rw [← eos]; exact List.mem_map_of_mem hy)
          · simp [ekbi]
          · simp [ekbo]
        have yR : y ∈ ([cN :: (os ++ [cR]),[sℓ,s₁,flipEnd' cN,s₂],[flipEnd' cR,kbi,kbo],[lI,lhi,lhm],
            [flipEnd' sℓ,flipEnd' lhm,aho]] ++ labX).flatten := by
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with (rfl | rfl | rfl | rfl | rfl) | hy | rfl | rfl <;> simp [hy]
        obtain ⟨i₁,i₂,i₃⟩ := inner _ hyn
        obtain ⟨f₁,f₂,f₃⟩ := freshL _ yR
        rcases hxn with h | h | h | h | h | h <;> rw [h] at e
        · exact i₁ e.symm
        · exact i₂ e.symm
        · exact i₃ e.symm
        · exact f₁ e.symm
        · exact f₃ e.symm
        · exact f₂ e.symm
      · -- an outside label: not an inner name, not a fresh one
        obtain ⟨o₁,o₂,o₃,-⟩ := notX y hy
        obtain ⟨f₁,f₂,f₃⟩ := freshL y (List.mem_flatten.mpr (by
          obtain ⟨row,hrow,hy'⟩ := List.mem_flatten.mp hy
          exact ⟨row,List.mem_append_right _ hrow,hy'⟩))
        rcases hxn with h | h | h | h | h | h <;> rw [h] at e
        · exact o₁ e.symm
        · exact o₂ e.symm
        · exact o₃ e.symm
        · exact f₁ e.symm
        · exact f₃ e.symm
        · exact f₂ e.symm)
  refine ⟨by simpa using ok.1,by simpa using ok.2,?_,?_⟩
  · -- the old rows: `h_mid`, `ℓ_A`, `n_A`, `r_B`
    refine .perm _ [[lI,lhi,lhm],[flipEnd' sℓ,flipEnd' lhm,aho],cN :: (os ++ [cR]),[sℓ,s₁,flipEnd' cN,s₂],
      [flipEnd' cR,kbi,kbo]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [lhm,lI,lhi] _ _ ⟨2,rfl⟩ ?_
    refine .perm _ [[flipEnd' sℓ,flipEnd' lhm,aho],[lhm,lI,lhi],cN :: (os ++ [cR]),[sℓ,s₁,flipEnd' cN,s₂],
      [flipEnd' cR,kbi,kbo]] _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ [flipEnd' lhm,aho,flipEnd' sℓ] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [[lhm,lI,lhi],[flipEnd' lhm,aho,flipEnd' sℓ],cN :: (os ++ [cR]),[sℓ,s₁,flipEnd' cN,s₂],
      [flipEnd' cR,kbi,kbo]] _ (List.Perm.swap _ _ _) ?_
    refine .contract lhm [lI,lhi] [aho,flipEnd' sℓ] _ _ ?_
    refine .rotate _ [flipEnd' sℓ,lI,lhi,aho] _ _ ⟨3,rfl⟩ ?_
    refine .perm _ [[sℓ,s₁,flipEnd' cN,s₂],[flipEnd' sℓ,lI,lhi,aho],cN :: (os ++ [cR]),[flipEnd' cR,kbi,kbo]] _
      (by
        rw [List.perm_iff_count]; intro z
        simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
        omega) ?_
    refine .contract sℓ [s₁,flipEnd' cN,s₂] [lI,lhi,aho] _ _ ?_
    refine .rotate _ [flipEnd' cN,s₂,lI,lhi,aho,s₁] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [cN :: (os ++ [cR]),[flipEnd' cN,s₂,lI,lhi,aho,s₁],[flipEnd' cR,kbi,kbo]] _
      (List.Perm.swap _ _ _) ?_
    refine .contract cN (os ++ [cR]) [s₂,lI,lhi,aho,s₁] _ _ ?_
    refine .rotate _ (cR :: ([s₂,lI,lhi,aho,s₁] ++ os)) _ _ ?_ ?_
    · have e : (os ++ [cR]) ++ [s₂,lI,lhi,aho,s₁] = os ++ (cR :: [s₂,lI,lhi,aho,s₁]) := by simp
      rw [e]
      exact List.isRotated_append
    refine .contract cR ([s₂,lI,lhi,aho,s₁] ++ os) [kbi,kbo] [] _ ?_
    exact .rotate _ _ _ _ ⟨0,by simp⟩ (.refl _)
  · -- the new rows: `g`, `b₀`, `y_m`, `ℓ_A`, `n_A`, then the loop `r_B`
    refine .perm _ [[lI,(ym,true),(g,false),s₂],[(g,true),(b₀,true),kbo],(nA,false) :: (os ++ [(rB,false)]),
      [(ℓA,false),s₁,(nA,true),(ym,false)],[(ℓA,true),lhi,aho],[(rB,true),kbi,(b₀,false)]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(g,false),s₂,lI,(ym,true)] _ _ ⟨2,rfl⟩ ?_
    refine .contract (g,false) [s₂,lI,(ym,true)] [(b₀,true),kbo] _ _ ?_
    refine .rotate _ [(b₀,true),kbo,s₂,lI,(ym,true)] _ _ ⟨3,rfl⟩ ?_
    refine .perm _ [[(rB,true),kbi,(b₀,false)],[(b₀,true),kbo,s₂,lI,(ym,true)],(nA,false) :: (os ++ [(rB,false)]),
      [(ℓA,false),s₁,(nA,true),(ym,false)],[(ℓA,true),lhi,aho]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(b₀,false),(rB,true),kbi] _ _ ⟨2,rfl⟩ ?_
    refine .contract (b₀,false) [(rB,true),kbi] [kbo,s₂,lI,(ym,true)] _ _ ?_
    refine .rotate _ [(ym,true),(rB,true),kbi,kbo,s₂,lI] _ _ ⟨5,rfl⟩ ?_
    refine .perm _ [[(ℓA,false),s₁,(nA,true),(ym,false)],[(ym,true),(rB,true),kbi,kbo,s₂,lI],
      (nA,false) :: (os ++ [(rB,false)]),[(ℓA,true),lhi,aho]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(ym,false),(ℓA,false),s₁,(nA,true)] _ _ ⟨3,rfl⟩ ?_
    refine .contract (ym,false) [(ℓA,false),s₁,(nA,true)] [(rB,true),kbi,kbo,s₂,lI] _ _ ?_
    refine .perm _ [[(ℓA,false),s₁,(nA,true),(rB,true),kbi,kbo,s₂,lI],[(ℓA,true),lhi,aho],
      (nA,false) :: (os ++ [(rB,false)])] _ (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
    refine .contract (ℓA,false) [s₁,(nA,true),(rB,true),kbi,kbo,s₂,lI] [lhi,aho] _ _ ?_
    refine .rotate _ [(nA,true),(rB,true),kbi,kbo,s₂,lI,lhi,aho,s₁] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [(nA,false) :: (os ++ [(rB,false)]),[(nA,true),(rB,true),kbi,kbo,s₂,lI,lhi,aho,s₁]] _
      (List.Perm.swap _ _ _) ?_
    refine .contract (nA,false) (os ++ [(rB,false)]) [(rB,true),kbi,kbo,s₂,lI,lhi,aho,s₁] [] _ ?_
    refine .rotate _ ((rB,false) :: (rB,true) :: ([kbi,kbo,s₂,lI,lhi,aho,s₁] ++ os)) _ _ ?_
      (.loop (rB,false) ([kbi,kbo,s₂,lI,lhi,aho,s₁] ++ os) [] _ (.rotate _ _ _ _ ?_ (.refl _)))
    · have e : (os ++ [(rB,false)]) ++ [(rB,true),kbi,kbo,s₂,lI,lhi,aho,s₁] =
          os ++ ((rB,false) :: (rB,true) :: [kbi,kbo,s₂,lI,lhi,aho,s₁]) := by simp
      rw [e]
      exact List.isRotated_append
    · have e : [kbi,kbo,s₂,lI,lhi,aho,s₁] ++ os = [kbi,kbo] ++ ([s₂,lI,lhi,aho,s₁] ++ os) := by simp
      rw [e]
      simpa using (List.isRotated_append (l := [kbi,kbo]) (l' := [s₂,lI,lhi,aho,s₁] ++ os))

/-- A ribbon with two ports in a region has no port outside it. -/
theorem labX_not_of_two (m : Macro) (wf : m.WellFormed) (R X : List MacroVertex) (hn : m.2.2.Perm (R ++ X))
    (labX : List (List (ℕ × Bool))) (hX : labX.map (List.map Prod.fst) = X.map fun v => v.2.map Prod.fst)
    (n : ℕ) (hc : 2 ≤ (portList R).count n) : ∀ y ∈ labX.flatten, y.1 ≠ n := by
  intro y hy e
  have h₁ : y.1 ∈ labX.flatten.map Prod.fst := List.mem_map_of_mem hy
  rw [List.map_flatten,hX] at h₁
  have hXn : 0 < (portList X).count n := by
    rw [List.count_pos_iff,← e]
    simpa [portList,List.flatMap] using h₁
  have hRn : n ∈ portList R := List.count_pos_iff.mp (by omega)
  obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hRn
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hpv
  have rib := wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) q hq
  have two := wf.twice _ rib
  have : (m.2.2.flatMap fun v => v.2.map Prod.fst).count q.1 = (portList R).count q.1 + (portList X).count q.1 := by
    rw [(hn.flatMap_right _).count_eq,List.flatMap_append,List.count_append]; rfl
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 800000 in
/-- **The plane slide of a leaf after the corner of `A` keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem slideAfterPlane_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others ++ X))
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wf' : (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).WellFormed)
    (planar : m.toMap.IsPlanar) :
    (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).toMap.IsPlanar := by
  set lIn := linkEnd f.leg f.links with hlIn
  have lInMem : lIn ∈ linkLegs f.leg f.links := linkEnd_mem _ _
  set common := decoderNode f.decoder f.input f.leg :: linkNodes (T.strip f.shore) f.leg f.links with hcommon
  -- the nodes that change; the decoder and the old strips of the leaf go with the rest
  set R₀ := [copyNode T.L (nA :: rB :: others),stripNode (T.strip s) ℓA y₁ y₂ nA,
    cornerNode (T.L.corner s) rB bin bout,cornerNode (T.L.corner s) ℓA hin hmid,
    cornerNode (T.L.corner f.shore) lIn hmid hout] with hR₀
  set R₀' := [copyNode T.L (nA :: rB :: others),stripNode (T.strip s) ℓA ym y₂ nA,
    cornerNode (T.L.corner s) ℓA hin hout,stripNode (T.strip f.shore) lIn y₁ ym g,
    cornerNode (T.L.corner f.shore) g bin b₀,cornerNode (T.L.corner s) rB b₀ bout] with hR₀'
  have hn₀ : m.2.2.Perm (R₀ ++ (common ++ X)) := by
    refine hn.trans ?_
    simp only [slideAfterOld,FringeLeaf.nodes,hR₀,hcommon,fin,fout,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the drawing before the renaming
  set mR := m.replaceRegion (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others)
    (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
    (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh m f nA rB ℓA ym y₁ b₀ hmid g) with hmR
  have hn₀' : mR.2.2.Perm (R₀' ++ (common ++ X)) := by
    refine (Macro.replaceRegion_nodes m _ _ _ _ X hn).trans ?_
    simp only [slideNewNodesAfterPlane,slideLeafBefore_nodes,hR₀',hcommon,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the names of the slide are distinct
  have ndN : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: [lIn]).Nodup :=
    (SymPlGH.Record.Direct.nodup_of_count_le_of_nodup (nd := nd)) fun x => by
      have hl : [lIn].count x ≤ (linkLegs f.leg f.links ++ chainYs f.links).count x := by
        by_cases hx : x = lIn
        · subst hx
          rw [List.count_singleton_self]
          exact List.count_pos_iff.mpr (List.mem_append_left _ lInMem)
        · rw [List.count_eq_zero.mpr (by simp [hx])]
          exact Nat.zero_le _
      simp only [List.count_cons,List.count_nil,List.count_append] at hl ⊢
      omega
  have planarR : mR.toMap.IsPlanar := by
    refine Macro.isPlanar_of_regionSteps m mR wf R₀ R₀' (common ++ X) hn₀ hn₀' ?_ planar
    intro labR labX hR hX ndL mate
    have portName := labels_portName m wf _ _ hn₀ labR labX hR hX
    have hR' : labR.map (List.map Prod.fst) =
        [nA :: rB :: others,[ℓA,y₁,nA,y₂],[rB,bin,bout],[ℓA,hin,hmid],[lIn,hmid,hout]] := by
      rw [hR]; simp [hR₀,copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]
    have two : ∀ n ∈ [nA,rB,ℓA,hmid], 2 ≤ (portList R₀).count n := by
      intro n hn'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn'
      rcases hn' with rfl | rfl | rfl | rfl <;>
        simp [hR₀,portList,copyNode,stripNode,cornerNode,List.count_cons] <;> omega
    have notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ rB ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid := fun y hy =>
      ⟨labX_not_of_two m wf _ _ hn₀ labX hX nA (two nA (by simp)) y hy,
        labX_not_of_two m wf _ _ hn₀ labX hX rB (two rB (by simp)) y hy,
        labX_not_of_two m wf _ _ hn₀ labX hX ℓA (two ℓA (by simp)) y hy,
        labX_not_of_two m wf _ _ hn₀ labX hX hmid (two hmid (by simp)) y hy⟩
    have freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ b₀ ∧ y.1 ≠ g := fun y hy =>
      ⟨fun e => ymNew (by rw [← e]; exact portName y hy),fun e => b₀New (by rw [← e]; exact portName y hy),
        fun e => gNew (by rw [← e]; exact portName y hy)⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ndN
    obtain ⟨labR',B,names',nd',mate',st,st'⟩ := slideAfter_rows others ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g
      lIn labR labX hR' ndL mate notX freshL
      (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; (first | (clear * -; tauto) | tauto))
      (by
        intro n hn'
        rcases List.mem_append.mp hn' with h | h
        · have := othersOut n h
          simp only [List.mem_cons,List.mem_append,not_or] at this
          exact ⟨this.1,this.2.1,this.2.2.1⟩
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | (clear * -; tauto) | tauto))
    refine ⟨labR',B,?_,nd',mate',st,st'⟩
    rw [names']
    simp [hR₀',copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]
  have wfR : mR.WellFormed := by
    have := Macro.wellFormed_rename _ wf' (Equiv.swap b₀ bin) (Equiv.injective _)
    rwa [show T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others =
      mR.rename (Equiv.swap b₀ bin) from rfl,Macro.rename_swap_swap] at this
  exact Macro.rename_isPlanar mR wfR _ (Equiv.injective _) planarR

set_option maxHeartbeats 800000 in
/-- **The plane slide of a leaf before the corner of `A` keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem slideBeforePlane_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others ++ X))
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wf' : (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).WellFormed)
    (planar : m.toMap.IsPlanar) :
    (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).toMap.IsPlanar := by
  set lIn := linkEnd f.leg f.links with hlIn
  have lInMem : lIn ∈ linkLegs f.leg f.links := linkEnd_mem _ _
  set common := decoderNode f.decoder f.input f.leg :: linkNodes (T.strip f.shore) f.leg f.links with hcommon
  -- the nodes that change; the decoder and the old strips of the leaf go with the rest
  set R₀ := [copyNode T.L (nA :: (others ++ [rB])),stripNode (T.strip s) ℓA y₁ y₂ nA,
    cornerNode (T.L.corner s) rB bin bout,cornerNode (T.L.corner f.shore) lIn hin hmid,
    cornerNode (T.L.corner s) ℓA hmid hout] with hR₀
  set R₀' := [copyNode T.L (nA :: (others ++ [rB])),stripNode (T.strip s) ℓA y₁ ym nA,
    cornerNode (T.L.corner s) ℓA hin hout,cornerNode (T.L.corner s) rB bin b₀,
    stripNode (T.strip f.shore) lIn ym y₂ g,cornerNode (T.L.corner f.shore) g b₀ bout] with hR₀'
  have hn₀ : m.2.2.Perm (R₀ ++ (common ++ X)) := by
    refine hn.trans ?_
    simp only [slideBeforeOldPlane,FringeLeaf.nodes,hR₀,hcommon,fin,fout,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the drawing before the renaming
  set mR := m.replaceRegion (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others)
    (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
    (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g) with hmR
  have hn₀' : mR.2.2.Perm (R₀' ++ (common ++ X)) := by
    refine (Macro.replaceRegion_nodes m _ _ _ _ X hn).trans ?_
    simp only [slideNewNodesPlane,slideLeaf_nodes,hR₀',hcommon,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the names of the slide are distinct
  have ndN : (nA :: rB :: ℓA :: y₁ :: y₂ :: ym :: hout :: bin :: bout :: b₀ :: g :: hin :: hmid :: [lIn]).Nodup :=
    (SymPlGH.Record.Direct.nodup_of_count_le_of_nodup (nd := nd)) fun x => by
      have hl : [lIn].count x ≤ (linkLegs f.leg f.links ++ chainYs f.links).count x := by
        by_cases hx : x = lIn
        · subst hx
          rw [List.count_singleton_self]
          exact List.count_pos_iff.mpr (List.mem_append_left _ lInMem)
        · rw [List.count_eq_zero.mpr (by simp [hx])]
          exact Nat.zero_le _
      simp only [List.count_cons,List.count_nil,List.count_append] at hl ⊢
      omega
  have planarR : mR.toMap.IsPlanar := by
    refine Macro.isPlanar_of_regionSteps m mR wf R₀ R₀' (common ++ X) hn₀ hn₀' ?_ planar
    intro labR labX hR hX ndL mate
    have portName := labels_portName m wf _ _ hn₀ labR labX hR hX
    have hR' : labR.map (List.map Prod.fst) =
        [nA :: (others ++ [rB]),[ℓA,y₁,nA,y₂],[rB,bin,bout],[lIn,hin,hmid],[ℓA,hmid,hout]] := by
      rw [hR]; simp [hR₀,copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]
    have two : ∀ n ∈ [nA,rB,ℓA,hmid], 2 ≤ (portList R₀).count n := by
      intro n hn'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn'
      rcases hn' with rfl | rfl | rfl | rfl <;>
        simp [hR₀,portList,copyNode,stripNode,cornerNode,List.count_cons] <;> omega
    have notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ rB ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid := fun y hy =>
      ⟨labX_not_of_two m wf _ _ hn₀ labX hX nA (two nA (by simp)) y hy,
        labX_not_of_two m wf _ _ hn₀ labX hX rB (two rB (by simp)) y hy,
        labX_not_of_two m wf _ _ hn₀ labX hX ℓA (two ℓA (by simp)) y hy,
        labX_not_of_two m wf _ _ hn₀ labX hX hmid (two hmid (by simp)) y hy⟩
    have freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ b₀ ∧ y.1 ≠ g := fun y hy =>
      ⟨fun e => ymNew (by rw [← e]; exact portName y hy),fun e => b₀New (by rw [← e]; exact portName y hy),
        fun e => gNew (by rw [← e]; exact portName y hy)⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ndN
    obtain ⟨labR',B,names',nd',mate',st,st'⟩ := slideBefore_rows others ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀
      g lIn labR labX hR' ndL mate notX freshL
      (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; (first | (clear * -; tauto) | tauto))
      (by
        intro n hn'
        rcases List.mem_append.mp hn' with h | h
        · have := othersOut n h
          simp only [List.mem_cons,List.mem_append,not_or] at this
          exact ⟨this.1,this.2.1,this.2.2.1⟩
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | (clear * -; tauto) | tauto))
    refine ⟨labR',B,?_,nd',mate',st,st'⟩
    rw [names']
    simp [hR₀',copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]
  have wfR : mR.WellFormed := by
    have := Macro.wellFormed_rename _ wf' (Equiv.swap b₀ bout) (Equiv.injective _)
    rwa [show T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others =
      mR.rename (Equiv.swap b₀ bout) from rfl,Macro.rename_swap_swap] at this
  exact Macro.rename_isPlanar mR wfR _ (Equiv.injective _) planarR

end ReplayTable

end SymPlGH.Record.Direct
