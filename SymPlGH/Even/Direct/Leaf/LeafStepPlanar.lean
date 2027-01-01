module

public import SymPlGH.Even.Direct.StemPlanar
public import SymPlGH.Even.Direct.Bigon.BigonSlidePlanar
public import SymPlGH.Even.Direct.Leaf.LeafPetalWriter
public import SymPlGH.Even.Direct.Leaf.LeafPetalDelete
public import SymPlGH.Even.Direct.RetireAll
public import SymPlGH.Even.Direct.Leaf.LeafDigonClose

/-!
# The steps of the black leaf petal keep the drawing plane

Lemmas 14.7, 14.9 and 14.23. The writers of the black leaf petal
replace regions by plane gadgets. On the port label rows:
* the contraction of the chain at a COPY node of one leg (`dropChain`) dissolves the strips of the chain into the
  remaining rows (`stemChain`) and leaves the one-leg COPY node on the last leg (`dropChain_isPlanar`);
* the graft of a leaf after or before the corner of `A` contracts the old nodes along the host ribbon between the
  corners, the corner leg of `A` and the COPY leg of `A` to one row, and the new nodes along the new COPY leg `g`, the
  cut wire `y_m`, the corner leg and the COPY leg, which closes the new face, to the same row (`graftAfter_rows`,
  `graftBefore_rows`, `graftAfter_isPlanar`, `graftBefore_isPlanar`);
* the deletion of a corner that reads its own host ribbon contracts its leg into the COPY node and closes the loop of
  the host ribbon (`deleteLoop_isPlanar`); so does the deletion of a lone corner with its one-leg COPY node
  (`deleteLoneCorner_isPlanar`). A closed region whose label rows reduce to one empty row, the labels of the rest
  closed under mates, may be deleted (`Macro.isPlanar_of_regionDelete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable


/-- **A writer step that deletes a closed region keeps a drawing plane** (Lemmas 14.9 and 14.23):
when every labelling of
`R` and of the rest `X` keeps the labels of `X` closed under mates and `R` reduces to one empty row, the drawing with
the nodes of `X` alone is plane. -/
theorem Macro.isPlanar_of_regionDelete (m m' : Macro) (wf : m.WellFormed) (R X : List MacroVertex)
    (hn : m.2.2.Perm (R ++ X)) (hn' : m'.2.2.Perm X)
    (key : ∀ labR labX : List (List (ℕ × Bool)),
      labR.map (List.map Prod.fst) = R.map (fun v => v.2.map Prod.fst) →
      labX.map (List.map Prod.fst) = X.map (fun v => v.2.map Prod.fst) →
      (labR ++ labX).flatten.Nodup → LabelsMated (labR ++ labX) →
      LabelsMated labX ∧ LabelSteps flipEnd' labR [[]])
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  set m₀ : Macro := (m.1,(m.2.1,R ++ X)) with hm₀
  obtain ⟨lab,-,pl₀,planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf)
    (show m₀.2.2.Perm m.2.2 from hn.symm) planar
  have names := pl₀.names
  simp only [hm₀,List.map_append] at names
  obtain ⟨labR,labX,rfl,hR,hX⟩ := List.map_eq_append_iff.mp names
  obtain ⟨mateX,sR⟩ := key labR labX hR hX pl₀.nodup pl₀.mate
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  have h₁ : RowsPlanar flipEnd' ([[]] ++ labX) := rows₀.steps (sR.append_rows labX)
  have h₂ : RowsPlanar flipEnd' labX := RowsPlanar.drop_nil h₁
  set m₀' : Macro := (m'.1,(m'.2.1,X)) with hm₀'
  have ndX : labX.flatten.Nodup := by
    have h := pl₀.nodup
    rw [List.flatten_append] at h
    exact (List.nodup_append.mp h).2.1
  have pl₀' : m₀'.PortLabels labX := ⟨by simp [hm₀',hX],ndX,mateX⟩
  obtain ⟨-,-,-,done⟩ := Macro.isPlanar_of_perm pl₀' (show m'.2.2.Perm m₀'.2.2 from hn')
    ((m₀'.isPlanar_iff_rowsPlanar pl₀').mpr h₂)
  exact done

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The contraction of the chain at a COPY node of one leg keeps the drawing plane** (Section 14):
on the port label rows, the strips of the chain contract and their `Y` ribbons dissolve (`stemChain`); the
COPY node of one leg is left on the last leg. -/
theorem dropChain_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ : ℕ) (links : List StripLink)
    (C : MacroVertex) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ (C :: X)))
    (hC : ∀ n ∈ C.2.map Prod.fst, n ∉ chainYs links)
    (nd : (linkLegs r₀ links ++ chainYs links).Nodup) (planar : m.toMap.IsPlanar) :
    (T.dropChain m s r₀ links).toMap.IsPlanar := by
  set R := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links with hR
  set ρ := mergeRename (chainPairs links) with hρ
  -- the drawing with the chain first
  set m₀ : Macro := (m.1,(m.2.1,R ++ (C :: X))) with hm₀
  obtain ⟨lab₀,-,pl₀,planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf) (show m₀.2.2.Perm m.2.2 from hn.symm)
    planar
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  -- the label rows of the chain and of the rest
  have names := pl₀.names
  simp only [hm₀,hR,List.cons_append,List.map_cons,List.map_append,List.append_assoc] at names
  obtain ⟨c,rest₁,rfl,hc,hrest₁⟩ := List.map_eq_cons_iff.mp names
  obtain ⟨labs,rest₂,rfl,hlabs,hrest₂⟩ := List.map_eq_append_iff.mp hrest₁
  obtain ⟨cl,Xlab,rfl,hcl,hX⟩ := List.map_eq_cons_iff.mp (by simpa using hrest₂)
  obtain ⟨c₀,rfl,hc₀⟩ : ∃ c₀ : ℕ × Bool, c = [c₀] ∧ c₀.1 = r₀ := by
    match c, hc with
    | [c₀], hc => exact ⟨c₀,rfl,by simpa [copyNode] using hc⟩
  obtain ⟨x',X',hx',rowsX,namesX⟩ := stemChain (T.strip s) cl links r₀ c₀ labs Xlab hlabs hc₀
    (by rw [hcl]; exact hC) nd (by simpa using rows₀)
  -- the contracted drawing, the one-leg COPY node first
  set mX : Macro := (m.1,(m.2.1,copyNode T.L [linkEnd r₀ links] :: C :: X.map (renameNode ρ))) with hmX
  have fixC : renameNode ρ C = C := renameNode_eq_self ρ C fun p hp => mergeRename_off_snd _ p.1 fun h => by
    have hy : p.1 ∈ chainYs links := by
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
      rw [← eq]
      exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    exact hC p.1 (List.mem_map_of_mem hp) hy
  have plX : mX.PortLabels ([x'] :: cl :: X') := by
    refine ⟨?_,rowsX.nodup,fun r f hrf => by
      have := rowsX.mate (r,f) hrf
      simpa [flipEnd'] using this⟩
    simp only [hmX,List.map_cons,namesX,hX,hcl,List.map_map]
    congr 1
    · simp [copyNode,hx']
    · congr 1
      refine List.map_congr_left fun v _ => ?_
      simp [renameNode,List.map_map,Function.comp_def,hρ,chainPairs]
  have planarX : mX.toMap.IsPlanar := (mX.isPlanar_iff_rowsPlanar plX).mpr rowsX
  -- the contracted drawing has the nodes of `mX` in another order
  have perm : (T.dropChain m s r₀ links).2.2.Perm mX.2.2 := by
    have e₁ : (eraseAll m.2.2 R).Perm (C :: X) := by
      have := eraseAll_perm R hn
      rwa [eraseAll_append_left] at this
    show ((eraseAll m.2.2 R).map (renameNode ρ) ++ [copyNode T.L [linkEnd r₀ links]]).Perm _
    refine ((e₁.map _).append_right _).trans ?_
    rw [List.map_cons,fixC,hmX]
    exact List.perm_append_comm
  obtain ⟨-,-,-,done⟩ := Macro.isPlanar_of_perm plX perm planarX
  exact done

/-- **The rows of the graft after the corner of `A`** (Lemmas 14.9 and 14.23): labels of the old
nodes (the COPY node, the
strip of `A`, the corner of `A`, the corner of the leaf) give labels of the new nodes (the COPY node with the new leg
`g`, the cut strip of `A`, the corner of `A`, the new strip of the leaf) such that both reduce to the same row. -/
theorem graftAfter_rows (others : List ℕ) (ℓA nA y₁ y₂ ym hin hmid hout g lIn : ℕ)
    (labR labX : List (List (ℕ × Bool)))
    (hR : labR.map (List.map Prod.fst) = [nA :: others,[ℓA,y₁,nA,y₂],[ℓA,hin,hmid],[lIn,hmid,hout]])
    (ndL : (labR ++ labX).flatten.Nodup) (mate : LabelsMated (labR ++ labX))
    (notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid)
    (freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ g)
    (ndI : [nA,ℓA,ym,g].Nodup)
    (inner : ∀ n ∈ others ++ [y₂,hin,hout,lIn,y₁], n ≠ nA ∧ n ≠ ℓA) :
    ∃ (labR' : List (List (ℕ × Bool))) (B : List (ℕ × Bool)),
      labR'.map (List.map Prod.fst) = [nA :: g :: others,[ℓA,ym,nA,y₂],[ℓA,hin,hout],[lIn,y₁,g,ym]] ∧
      (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) ∧
      LabelSteps flipEnd' labR [B] ∧ LabelSteps flipEnd' labR' [B] := by
  obtain ⟨Cr,l₁,rfl,eC,h₁⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨Sr,l₂,rfl,eS,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨Ar,l₃,rfl,eA,h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨Lr,l₄,rfl,eL,h₄⟩ := List.map_eq_cons_iff.mp h₃
  obtain rfl : l₄ = [] := List.map_eq_nil_iff.mp h₄
  obtain ⟨cN,os,rfl,ecN,eos⟩ : ∃ cN os, Cr = cN :: os ∧ cN.1 = nA ∧ os.map Prod.fst = others := by
    match Cr, eC with
    | cN :: os, h =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨cN,os,rfl,h.1,h.2⟩
  obtain ⟨sℓ,s₁,sN,s₂,rfl,esℓ,es₁,esN,es₂⟩ : ∃ sℓ s₁ sN s₂ : ℕ × Bool, Sr = [sℓ,s₁,sN,s₂] ∧ sℓ.1 = ℓA ∧ s₁.1 = y₁ ∧
      sN.1 = nA ∧ s₂.1 = y₂ := by
    match Sr, eS with
    | [sℓ,s₁,sN,s₂], h =>
        simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
        exact ⟨sℓ,s₁,sN,s₂,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  obtain ⟨aℓ,ahi,ahm,rfl,eaℓ,eahi,eahm⟩ := three_of_map_fst eA
  obtain ⟨lI,lhm,lho,rfl,elI,elhm,elho⟩ := three_of_map_fst eL
  -- distinct labels in the old rows, so the two ends of each inner ribbon are mates
  have ndR : (cN :: os ++ ([sℓ,s₁,sN,s₂] ++ ([aℓ,ahi,ahm] ++ [lI,lhm,lho]))).Nodup := by
    have h := ndL
    rw [List.flatten_append] at h
    simpa using (List.nodup_append.mp h).1
  have dC := List.disjoint_of_nodup_append ndR
  have ndS := (List.nodup_append.mp ndR).2.1
  have dS := List.disjoint_of_nodup_append ndS
  have ndA := (List.nodup_append.mp ndS).2.1
  have dA := List.disjoint_of_nodup_append ndA
  have fsN : sN = flipEnd' cN := eq_flipEnd'_of_name (by rw [esN,ecN]) fun e =>
    dC (show cN ∈ cN :: os by simp) (by rw [← e]; simp)
  have faℓ : aℓ = flipEnd' sℓ := eq_flipEnd'_of_name (by rw [eaℓ,esℓ]) fun e =>
    dS (show sℓ ∈ [sℓ,s₁,sN,s₂] by simp) (by rw [← e]; simp)
  have flhm : lhm = flipEnd' ahm := eq_flipEnd'_of_name (by rw [elhm,eahm]) fun e =>
    dA (show ahm ∈ [aℓ,ahi,ahm] by simp) (by rw [← e]; simp)
  subst fsN faℓ flhm
  -- the new labels: the boundary kept, the inner ribbons fresh
  refine ⟨[(nA,false) :: (g,false) :: os,[(ℓA,false),(ym,false),(nA,true),s₂],[(ℓA,true),ahi,lho],
    [lI,s₁,(g,true),(ym,true)]],os ++ [s₂,ahi,lho,lI,s₁],?_,?_⟩
  · simp [eos,es₂,eahi,elho,elI,es₁]
  have ok := regionLabels_ok' _ [[(nA,false),(g,false)] ++ os,[(ℓA,false),(ym,false),(nA,true),s₂],
    [(ℓA,true),ahi,lho],[lI,s₁,(g,true),(ym,true)]] labX
    (os ++ [s₂,ahi,lho,lI,s₁]) [cN,flipEnd' cN,sℓ,flipEnd' sℓ,ahm,flipEnd' ahm]
    [(nA,false),(nA,true),(ℓA,false),(ℓA,true),(ym,false),(ym,true),(g,false),(g,true)]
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
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'])
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,
        List.nodup_cons,Prod.mk.injEq] at ndI ⊢
      tauto)
    (by
      intro x hx y hy e
      have hxn : x.1 = nA ∨ x.1 = ℓA ∨ x.1 = ym ∨ x.1 = g := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases List.mem_append.mp hy with hy | hy
      · -- a boundary label: an old name, not an inner one and not a fresh one
        have hyn : y.1 ∈ others ++ [y₂,hin,hout,lIn,y₁] := by
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ (by rw [← eos]; exact List.mem_map_of_mem hy)
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [es₂,eahi,elho,elI,es₁]
        have yR : y ∈
            ([cN :: os,[sℓ,s₁,flipEnd' cN,s₂],[flipEnd' sℓ,ahi,ahm],[lI,flipEnd' ahm,lho]] ++ labX).flatten := by
          rcases List.mem_append.mp hy with hy | hy
          · simp [hy]
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
        obtain ⟨i₁,i₂⟩ := inner _ hyn
        obtain ⟨f₁,f₂⟩ := freshL _ yR
        rcases hxn with h | h | h | h <;> rw [h] at e
        · exact i₁ e.symm
        · exact i₂ e.symm
        · exact f₁ e.symm
        · exact f₂ e.symm
      · -- an outside label: not an inner name, not a fresh one
        obtain ⟨o₁,o₂,-⟩ := notX y hy
        obtain ⟨f₁,f₂⟩ := freshL y (List.mem_flatten.mpr (by
          obtain ⟨row,hrow,hy'⟩ := List.mem_flatten.mp hy
          exact ⟨row,List.mem_append_right _ hrow,hy'⟩))
        rcases hxn with h | h | h | h <;> rw [h] at e
        · exact o₁ e.symm
        · exact o₂ e.symm
        · exact f₁ e.symm
        · exact f₂ e.symm)
  refine ⟨by simpa using ok.1,by simpa using ok.2,?_,?_⟩
  · -- the old rows: `h_mid`, `ℓ_A`, `n_A`
    refine .perm _ [[flipEnd' sℓ,ahi,ahm],[lI,flipEnd' ahm,lho],cN :: os,[sℓ,s₁,flipEnd' cN,s₂]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [ahm,flipEnd' sℓ,ahi] _ _ ⟨2,rfl⟩ ?_
    refine .perm _ [[lI,flipEnd' ahm,lho],[ahm,flipEnd' sℓ,ahi],cN :: os,[sℓ,s₁,flipEnd' cN,s₂]] _
      (List.Perm.swap _ _ _) ?_
    refine .rotate _ [flipEnd' ahm,lho,lI] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [[ahm,flipEnd' sℓ,ahi],[flipEnd' ahm,lho,lI],cN :: os,[sℓ,s₁,flipEnd' cN,s₂]] _
      (List.Perm.swap _ _ _) ?_
    refine .contract ahm [flipEnd' sℓ,ahi] [lho,lI] _ _ ?_
    refine .perm _ [[sℓ,s₁,flipEnd' cN,s₂],[flipEnd' sℓ,ahi,lho,lI],cN :: os] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .contract sℓ [s₁,flipEnd' cN,s₂] [ahi,lho,lI] _ _ ?_
    refine .rotate _ [flipEnd' cN,s₂,ahi,lho,lI,s₁] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [cN :: os,[flipEnd' cN,s₂,ahi,lho,lI,s₁]] _ (List.Perm.swap _ _ _) ?_
    exact .contract cN os [s₂,ahi,lho,lI,s₁] [] _ (.refl _)
  · -- the new rows: `g`, `y_m`, `ℓ_A`, then the loop `n_A`
    refine .rotate _ ((g,false) :: (os ++ [(nA,false)])) _ _ ⟨1,by simp⟩ ?_
    refine .perm _ [[lI,s₁,(g,true),(ym,true)],(g,false) :: (os ++ [(nA,false)]),
      [(ℓA,false),(ym,false),(nA,true),s₂],[(ℓA,true),ahi,lho]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(g,true),(ym,true),lI,s₁] _ _ ⟨2,rfl⟩ ?_
    refine .perm _ [(g,false) :: (os ++ [(nA,false)]),[(g,true),(ym,true),lI,s₁],
      [(ℓA,false),(ym,false),(nA,true),s₂],[(ℓA,true),ahi,lho]] _ (List.Perm.swap _ _ _) ?_
    refine .contract (g,false) (os ++ [(nA,false)]) [(ym,true),lI,s₁] _ _ ?_
    refine .rotate _ ((ym,true) :: ([lI,s₁] ++ (os ++ [(nA,false)]))) _ _ (by
      have := List.isRotated_append (l := os ++ [(nA,false)]) (l' := [(ym,true),lI,s₁])
      simpa using this) ?_
    refine .perm _ [[(ℓA,false),(ym,false),(nA,true),s₂],(ym,true) :: ([lI,s₁] ++ (os ++ [(nA,false)])),
      [(ℓA,true),ahi,lho]] _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ [(ym,false),(nA,true),s₂,(ℓA,false)] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [(ym,true) :: ([lI,s₁] ++ (os ++ [(nA,false)])),[(ym,false),(nA,true),s₂,(ℓA,false)],
      [(ℓA,true),ahi,lho]] _ (List.Perm.swap _ _ _) ?_
    refine .contract (ym,true) ([lI,s₁] ++ (os ++ [(nA,false)])) [(nA,true),s₂,(ℓA,false)] _ _ ?_
    refine .rotate _ ((ℓA,false) :: ([lI,s₁] ++ (os ++ [(nA,false)]) ++ [(nA,true),s₂])) _ _ (by
      have := List.isRotated_append (l := [lI,s₁] ++ (os ++ [(nA,false)]) ++ [(nA,true),s₂]) (l' := [(ℓA,false)])
      simpa using this) ?_
    refine .contract (ℓA,false) ([lI,s₁] ++ (os ++ [(nA,false)]) ++ [(nA,true),s₂]) [ahi,lho] _ _ ?_
    refine .rotate _ ((nA,false) :: (nA,true) :: ([s₂,ahi,lho] ++ ([lI,s₁] ++ os))) _ _ (by
      have := List.isRotated_append (l := [lI,s₁] ++ os) (l' := [(nA,false),(nA,true),s₂,ahi,lho])
      simpa using this) ?_
    refine .loop (nA,false) ([s₂,ahi,lho] ++ ([lI,s₁] ++ os)) [] _ ?_
    refine .rotate _ (os ++ [s₂,ahi,lho,lI,s₁]) _ _ (by
      have := List.isRotated_append (l := [s₂,ahi,lho,lI,s₁]) (l' := os)
      simpa using this) (.refl _)

/-- **The rows of the graft before the corner of `A`** (Lemmas 14.9 and 14.23): labels of the old
nodes (the COPY node, the
strip of `A`, the corner of the leaf, the corner of `A`) give labels of the new nodes (the COPY node with the new leg
`g` last, the cut strip of `A`, the corner of `A`, the new strip of the leaf) such that both reduce to the same row. -/
theorem graftBefore_rows (others : List ℕ) (ℓA nA y₁ y₂ ym hin hmid hout g lIn : ℕ)
    (labR labX : List (List (ℕ × Bool)))
    (hR : labR.map (List.map Prod.fst) = [nA :: others,[ℓA,y₁,nA,y₂],[lIn,hin,hmid],[ℓA,hmid,hout]])
    (ndL : (labR ++ labX).flatten.Nodup) (mate : LabelsMated (labR ++ labX))
    (notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid)
    (freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ g)
    (ndI : [nA,ℓA,ym,g].Nodup)
    (inner : ∀ n ∈ others ++ [y₂,lIn,hin,hout,y₁], n ≠ nA ∧ n ≠ ℓA) :
    ∃ (labR' : List (List (ℕ × Bool))) (B : List (ℕ × Bool)),
      labR'.map (List.map Prod.fst) = [nA :: (others ++ [g]),[ℓA,y₁,nA,ym],[ℓA,hin,hout],[lIn,ym,g,y₂]] ∧
      (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) ∧
      LabelSteps flipEnd' labR [B] ∧ LabelSteps flipEnd' labR' [B] := by
  obtain ⟨Cr,l₁,rfl,eC,h₁⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨Sr,l₂,rfl,eS,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨Lr,l₃,rfl,eL,h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨Ar,l₄,rfl,eA,h₄⟩ := List.map_eq_cons_iff.mp h₃
  obtain rfl : l₄ = [] := List.map_eq_nil_iff.mp h₄
  obtain ⟨cN,os,rfl,ecN,eos⟩ : ∃ cN os, Cr = cN :: os ∧ cN.1 = nA ∧ os.map Prod.fst = others := by
    match Cr, eC with
    | cN :: os, h =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨cN,os,rfl,h.1,h.2⟩
  obtain ⟨sℓ,s₁,sN,s₂,rfl,esℓ,es₁,esN,es₂⟩ : ∃ sℓ s₁ sN s₂ : ℕ × Bool, Sr = [sℓ,s₁,sN,s₂] ∧ sℓ.1 = ℓA ∧ s₁.1 = y₁ ∧
      sN.1 = nA ∧ s₂.1 = y₂ := by
    match Sr, eS with
    | [sℓ,s₁,sN,s₂], h =>
        simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
        exact ⟨sℓ,s₁,sN,s₂,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  obtain ⟨lI,lhi,lhm,rfl,elI,elhi,elhm⟩ := three_of_map_fst eL
  obtain ⟨aℓ,ahm,aho,rfl,eaℓ,eahm,eaho⟩ := three_of_map_fst eA
  -- distinct labels in the old rows, so the two ends of each inner ribbon are mates
  have ndR : (cN :: os ++ ([sℓ,s₁,sN,s₂] ++ ([lI,lhi,lhm] ++ [aℓ,ahm,aho]))).Nodup := by
    have h := ndL
    rw [List.flatten_append] at h
    simpa using (List.nodup_append.mp h).1
  have dC := List.disjoint_of_nodup_append ndR
  have ndS := (List.nodup_append.mp ndR).2.1
  have dS := List.disjoint_of_nodup_append ndS
  have ndL' := (List.nodup_append.mp ndS).2.1
  have dL := List.disjoint_of_nodup_append ndL'
  have fsN : sN = flipEnd' cN := eq_flipEnd'_of_name (by rw [esN,ecN]) fun e =>
    dC (show cN ∈ cN :: os by simp) (by rw [← e]; simp)
  have faℓ : aℓ = flipEnd' sℓ := eq_flipEnd'_of_name (by rw [eaℓ,esℓ]) fun e =>
    dS (show sℓ ∈ [sℓ,s₁,sN,s₂] by simp) (by rw [← e]; simp)
  have fahm : ahm = flipEnd' lhm := eq_flipEnd'_of_name (by rw [eahm,elhm]) fun e =>
    dL (show lhm ∈ [lI,lhi,lhm] by simp) (by rw [← e]; simp)
  subst fsN faℓ fahm
  -- the new labels: the boundary kept, the inner ribbons fresh
  refine ⟨[(nA,false) :: (os ++ [(g,false)]),[(ℓA,false),s₁,(nA,true),(ym,false)],[(ℓA,true),lhi,aho],
    [lI,(ym,true),(g,true),s₂]],os ++ [s₂,lI,lhi,aho,s₁],?_,?_⟩
  · simp [eos,es₂,elhi,eaho,elI,es₁]
  have ok := regionLabels_ok' _ [[(nA,false)] ++ (os ++ [(g,false)]),[(ℓA,false),s₁,(nA,true),(ym,false)],
    [(ℓA,true),lhi,aho],[lI,(ym,true),(g,true),s₂]] labX
    (os ++ [s₂,lI,lhi,aho,s₁]) [cN,flipEnd' cN,sℓ,flipEnd' sℓ,lhm,flipEnd' lhm]
    [(nA,false),(nA,true),(ℓA,false),(ℓA,true),(ym,false),(ym,true),(g,false),(g,true)]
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
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'])
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,
        List.nodup_cons,Prod.mk.injEq] at ndI ⊢
      tauto)
    (by
      intro x hx y hy e
      have hxn : x.1 = nA ∨ x.1 = ℓA ∨ x.1 = ym ∨ x.1 = g := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases List.mem_append.mp hy with hy | hy
      · -- a boundary label: an old name, not an inner one and not a fresh one
        have hyn : y.1 ∈ others ++ [y₂,lIn,hin,hout,y₁] := by
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ (by rw [← eos]; exact List.mem_map_of_mem hy)
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [es₂,elhi,eaho,elI,es₁]
        have yR : y ∈ ([cN :: os,[sℓ,s₁,flipEnd' cN,s₂],[lI,lhi,lhm],[flipEnd' sℓ,flipEnd' lhm,aho]] ++
            labX).flatten := by
          rcases List.mem_append.mp hy with hy | hy
          · simp [hy]
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
        obtain ⟨i₁,i₂⟩ := inner _ hyn
        obtain ⟨f₁,f₂⟩ := freshL _ yR
        rcases hxn with h | h | h | h <;> rw [h] at e
        · exact i₁ e.symm
        · exact i₂ e.symm
        · exact f₁ e.symm
        · exact f₂ e.symm
      · -- an outside label: not an inner name, not a fresh one
        obtain ⟨o₁,o₂,-⟩ := notX y hy
        obtain ⟨f₁,f₂⟩ := freshL y (List.mem_flatten.mpr (by
          obtain ⟨row,hrow,hy'⟩ := List.mem_flatten.mp hy
          exact ⟨row,List.mem_append_right _ hrow,hy'⟩))
        rcases hxn with h | h | h | h <;> rw [h] at e
        · exact o₁ e.symm
        · exact o₂ e.symm
        · exact f₁ e.symm
        · exact f₂ e.symm)
  refine ⟨by simpa using ok.1,by simpa using ok.2,?_,?_⟩
  · -- the old rows: `h_mid`, `ℓ_A`, `n_A`
    refine .perm _ [[lI,lhi,lhm],[flipEnd' sℓ,flipEnd' lhm,aho],cN :: os,[sℓ,s₁,flipEnd' cN,s₂]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [lhm,lI,lhi] _ _ ⟨2,rfl⟩ ?_
    refine .perm _ [[flipEnd' sℓ,flipEnd' lhm,aho],[lhm,lI,lhi],cN :: os,[sℓ,s₁,flipEnd' cN,s₂]] _
      (List.Perm.swap _ _ _) ?_
    refine .rotate _ [flipEnd' lhm,aho,flipEnd' sℓ] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [[lhm,lI,lhi],[flipEnd' lhm,aho,flipEnd' sℓ],cN :: os,[sℓ,s₁,flipEnd' cN,s₂]] _
      (List.Perm.swap _ _ _) ?_
    refine .contract lhm [lI,lhi] [aho,flipEnd' sℓ] _ _ ?_
    refine .rotate _ [flipEnd' sℓ,lI,lhi,aho] _ _ ⟨3,rfl⟩ ?_
    refine .perm _ [[sℓ,s₁,flipEnd' cN,s₂],[flipEnd' sℓ,lI,lhi,aho],cN :: os] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .contract sℓ [s₁,flipEnd' cN,s₂] [lI,lhi,aho] _ _ ?_
    refine .rotate _ [flipEnd' cN,s₂,lI,lhi,aho,s₁] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [cN :: os,[flipEnd' cN,s₂,lI,lhi,aho,s₁]] _ (List.Perm.swap _ _ _) ?_
    exact .contract cN os [s₂,lI,lhi,aho,s₁] [] _ (.refl _)
  · -- the new rows: `g`, `y_m`, `ℓ_A`, then the loop `n_A`
    refine .rotate _ ((g,false) :: (nA,false) :: os) _ _ (by
      have := List.isRotated_append (l := (nA,false) :: os) (l' := [(g,false)])
      simpa using this) ?_
    refine .perm _ [[lI,(ym,true),(g,true),s₂],(g,false) :: (nA,false) :: os,
      [(ℓA,false),s₁,(nA,true),(ym,false)],[(ℓA,true),lhi,aho]] _ (by
      rw [List.perm_iff_count]; intro z
      simp only [List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) ?_
    refine .rotate _ [(g,true),s₂,lI,(ym,true)] _ _ ⟨2,rfl⟩ ?_
    refine .perm _ [(g,false) :: (nA,false) :: os,[(g,true),s₂,lI,(ym,true)],
      [(ℓA,false),s₁,(nA,true),(ym,false)],[(ℓA,true),lhi,aho]] _ (List.Perm.swap _ _ _) ?_
    refine .contract (g,false) ((nA,false) :: os) [s₂,lI,(ym,true)] _ _ ?_
    refine .rotate _ ((ym,true) :: ((nA,false) :: os ++ [s₂,lI])) _ _ (by
      have := List.isRotated_append (l := (nA,false) :: os ++ [s₂,lI]) (l' := [(ym,true)])
      simpa using this) ?_
    refine .perm _ [[(ℓA,false),s₁,(nA,true),(ym,false)],(ym,true) :: ((nA,false) :: os ++ [s₂,lI]),
      [(ℓA,true),lhi,aho]] _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ [(ym,false),(ℓA,false),s₁,(nA,true)] _ _ ⟨3,rfl⟩ ?_
    refine .perm _ [(ym,true) :: ((nA,false) :: os ++ [s₂,lI]),[(ym,false),(ℓA,false),s₁,(nA,true)],
      [(ℓA,true),lhi,aho]] _ (List.Perm.swap _ _ _) ?_
    refine .contract (ym,true) ((nA,false) :: os ++ [s₂,lI]) [(ℓA,false),s₁,(nA,true)] _ _ ?_
    refine .rotate _ ((ℓA,false) :: ([s₁,(nA,true)] ++ ((nA,false) :: os ++ [s₂,lI]))) _ _ (by
      have := List.isRotated_append (l := (nA,false) :: os ++ [s₂,lI]) (l' := [(ℓA,false),s₁,(nA,true)])
      simpa using this) ?_
    refine .contract (ℓA,false) ([s₁,(nA,true)] ++ ((nA,false) :: os ++ [s₂,lI])) [lhi,aho] _ _ ?_
    refine .rotate _ ((nA,true) :: (nA,false) :: (os ++ [s₂,lI,lhi,aho] ++ [s₁])) _ _ (by
      have := List.isRotated_append (l := [s₁]) (l' := (nA,true) :: (nA,false) :: (os ++ [s₂,lI,lhi,aho]))
      simpa using this) ?_
    refine .loop (nA,true) (os ++ [s₂,lI,lhi,aho] ++ [s₁]) [] _ ?_
    refine .rotate _ (os ++ [s₂,lI,lhi,aho,s₁]) _ _ ⟨0,by simp⟩ (.refl _)

/-- **The graft of a leaf after the corner of `A` keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem graftAfter_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) (planar : m.toMap.IsPlanar) :
    (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others).toMap.IsPlanar := by
  set X := eraseAll m.2.2 (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others) with hX
  have hn : m.2.2.Perm (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others ++ X) :=
    (eraseAll_append_perm m.2.2 _ sub).symm.trans List.perm_append_comm
  set lIn := linkEnd f.leg f.links with hlIn
  have lInMem : lIn ∈ linkLegs f.leg f.links := linkEnd_mem _ _
  set common := decoderNode f.decoder f.input f.leg :: linkNodes (T.strip f.shore) f.leg f.links with hcommon
  -- the nodes that change; the decoder and the old strips of the leaf go with the rest
  set R₀ := [copyNode T.L (nA :: others),stripNode (T.strip s) ℓA y₁ y₂ nA,
    cornerNode (T.L.corner s) ℓA hin hmid,cornerNode (T.L.corner f.shore) lIn hmid hout] with hR₀
  set R₀' := [copyNode T.L (nA :: g :: others),stripNode (T.strip s) ℓA ym y₂ nA,
    cornerNode (T.L.corner s) ℓA hin hout,stripNode (T.strip f.shore) lIn y₁ ym g] with hR₀'
  have hn₀ : m.2.2.Perm (R₀ ++ (common ++ X)) := by
    refine hn.trans ?_
    simp only [graftAfterOld,FringeLeaf.nodes,hR₀,hcommon,fin,fout,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have hn₀' : (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.2.Perm (R₀' ++ (common ++ X)) := by
    refine (Macro.replaceRegion_nodes m _ _ _ _ X hn).trans ?_
    simp only [graftAfterNew,graftNodes,linkNodes_append_single,hR₀',hcommon,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the names of the graft are distinct
  have ndN : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: [lIn]).Nodup :=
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
  refine Macro.isPlanar_of_regionSteps m _ wf R₀ R₀' (common ++ X) hn₀ hn₀' ?_ planar
  intro labR labX hR hX ndL mate
  have portName := labels_portName m wf _ _ hn₀ labR labX hR hX
  have hR' : labR.map (List.map Prod.fst) = [nA :: others,[ℓA,y₁,nA,y₂],[ℓA,hin,hmid],[lIn,hmid,hout]] := by
    rw [hR]; simp [hR₀,copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]
  have two : ∀ n ∈ [nA,ℓA,hmid], 2 ≤ (portList R₀).count n := by
    intro n hn'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn'
    rcases hn' with rfl | rfl | rfl <;>
      simp [hR₀,portList,copyNode,stripNode,cornerNode,List.count_cons] <;> omega
  have notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid := fun y hy =>
    ⟨labX_not_of_two m wf _ _ hn₀ labX hX nA (two nA (by simp)) y hy,
      labX_not_of_two m wf _ _ hn₀ labX hX ℓA (two ℓA (by simp)) y hy,
      labX_not_of_two m wf _ _ hn₀ labX hX hmid (two hmid (by simp)) y hy⟩
  have freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ g := fun y hy =>
    ⟨fun e => ymNew (by rw [← e]; exact portName y hy),fun e => gNew (by rw [← e]; exact portName y hy)⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ndN
  obtain ⟨labR',B,names',nd',mate',st,st'⟩ := graftAfter_rows others ℓA nA y₁ y₂ ym hin hmid hout g lIn labR labX
    hR' ndL mate notX freshL
    (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; tauto)
    (by
      intro n hn'
      rcases List.mem_append.mp hn' with h | h
      · have := othersOut n h
        simp only [List.mem_cons,List.mem_append,not_or] at this
        exact ⟨this.1,this.2.1⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> tauto)
  refine ⟨labR',B,?_,nd',mate',st,st'⟩
  rw [names']
  simp [hR₀',copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]

/-- **The graft of a leaf before the corner of `A` keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem graftBefore_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) (planar : m.toMap.IsPlanar) :
    (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others).toMap.IsPlanar := by
  set X := eraseAll m.2.2 (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others) with hX
  have hn : m.2.2.Perm (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others ++ X) :=
    (eraseAll_append_perm m.2.2 _ sub).symm.trans List.perm_append_comm
  set lIn := linkEnd f.leg f.links with hlIn
  have lInMem : lIn ∈ linkLegs f.leg f.links := linkEnd_mem _ _
  set common := decoderNode f.decoder f.input f.leg :: linkNodes (T.strip f.shore) f.leg f.links with hcommon
  set R₀ := [copyNode T.L (nA :: others),stripNode (T.strip s) ℓA y₁ y₂ nA,
    cornerNode (T.L.corner f.shore) lIn hin hmid,cornerNode (T.L.corner s) ℓA hmid hout] with hR₀
  set R₀' := [copyNode T.L (nA :: (others ++ [g])),stripNode (T.strip s) ℓA y₁ ym nA,
    cornerNode (T.L.corner s) ℓA hin hout,stripNode (T.strip f.shore) lIn ym y₂ g] with hR₀'
  have hn₀ : m.2.2.Perm (R₀ ++ (common ++ X)) := by
    refine hn.trans ?_
    simp only [graftBeforeOld,FringeLeaf.nodes,hR₀,hcommon,fin,fout,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have hn₀' : (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.2.Perm (R₀' ++ (common ++ X)) := by
    refine (Macro.replaceRegion_nodes m _ _ _ _ X hn).trans ?_
    simp only [graftBeforeNew,graftNodes,linkNodes_append_single,hR₀',hcommon,hlIn]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have ndN : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: [lIn]).Nodup :=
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
  refine Macro.isPlanar_of_regionSteps m _ wf R₀ R₀' (common ++ X) hn₀ hn₀' ?_ planar
  intro labR labX hR hX ndL mate
  have portName := labels_portName m wf _ _ hn₀ labR labX hR hX
  have hR' : labR.map (List.map Prod.fst) = [nA :: others,[ℓA,y₁,nA,y₂],[lIn,hin,hmid],[ℓA,hmid,hout]] := by
    rw [hR]; simp [hR₀,copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]
  have two : ∀ n ∈ [nA,ℓA,hmid], 2 ≤ (portList R₀).count n := by
    intro n hn'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn'
    rcases hn' with rfl | rfl | rfl <;>
      simp [hR₀,portList,copyNode,stripNode,cornerNode,List.count_cons] <;> omega
  have notX : ∀ y ∈ labX.flatten, y.1 ≠ nA ∧ y.1 ≠ ℓA ∧ y.1 ≠ hmid := fun y hy =>
    ⟨labX_not_of_two m wf _ _ hn₀ labX hX nA (two nA (by simp)) y hy,
      labX_not_of_two m wf _ _ hn₀ labX hX ℓA (two ℓA (by simp)) y hy,
      labX_not_of_two m wf _ _ hn₀ labX hX hmid (two hmid (by simp)) y hy⟩
  have freshL : ∀ y ∈ (labR ++ labX).flatten, y.1 ≠ ym ∧ y.1 ≠ g := fun y hy =>
    ⟨fun e => ymNew (by rw [← e]; exact portName y hy),fun e => gNew (by rw [← e]; exact portName y hy)⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ndN
  obtain ⟨labR',B,names',nd',mate',st,st'⟩ := graftBefore_rows others ℓA nA y₁ y₂ ym hin hmid hout g lIn labR labX
    hR' ndL mate notX freshL
    (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]; tauto)
    (by
      intro n hn'
      rcases List.mem_append.mp hn' with h | h
      · have := othersOut n h
        simp only [List.mem_cons,List.mem_append,not_or] at this
        exact ⟨this.1,this.2.1⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> tauto)
  refine ⟨labR',B,?_,nd',mate',st,st'⟩
  rw [names']
  simp [hR₀',copyNode,stripNode,cornerNode,List.map_map,Function.comp_def]

/-- **The deletion of a corner that reads its own host ribbon keeps the drawing plane**
(Lemmas 14.9 and 14.23): on the port
label rows its leg contracts into the COPY node and the host ribbon closes a loop. -/
theorem deleteLoop_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓA h : ℕ) (ox : List ℕ)
    (sub : [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2)
    (planar : m.toMap.IsPlanar) : (T.deleteLoop m s ℓA h ox).toMap.IsPlanar := by
  set R := [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h] with hR
  set X := eraseAll m.2.2 R with hX
  have hn : m.2.2.Perm (R ++ X) := (eraseAll_append_perm m.2.2 _ sub).symm.trans List.perm_append_comm
  have hn' : (T.deleteLoop m s ℓA h ox).2.2.Perm ([copyNode T.L ox] ++ X) :=
    (Macro.replaceRegion_nodes m _ _ _ _ X hn).trans List.perm_append_comm
  refine Macro.isPlanar_of_regionSteps m _ wf R [copyNode T.L ox] X hn hn' ?_ planar
  intro labR labX hR' hX' ndL mate
  have hR'' : labR.map (List.map Prod.fst) = [ℓA :: ox,[ℓA,h,h]] := by
    rw [hR']; simp [hR,copyNode,cornerNode,List.map_map,Function.comp_def]
  obtain ⟨Cr,l₁,rfl,eC,h₁⟩ := List.map_eq_cons_iff.mp hR''
  obtain ⟨Ar,l₂,rfl,eA,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain rfl : l₂ = [] := List.map_eq_nil_iff.mp h₂
  obtain ⟨cℓ,os,rfl,ecℓ,eos⟩ : ∃ cℓ os, Cr = cℓ :: os ∧ cℓ.1 = ℓA ∧ os.map Prod.fst = ox := by
    match Cr, eC with
    | cℓ :: os, h =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨cℓ,os,rfl,h.1,h.2⟩
  obtain ⟨aℓ,a₁,a₂,rfl,eaℓ,ea₁,ea₂⟩ := three_of_map_fst eA
  have ndR : (cℓ :: os ++ [aℓ,a₁,a₂]).Nodup := by
    have h := ndL
    rw [List.flatten_append] at h
    simpa using (List.nodup_append.mp h).1
  have dC := List.disjoint_of_nodup_append ndR
  have faℓ : aℓ = flipEnd' cℓ := eq_flipEnd'_of_name (by rw [eaℓ,ecℓ]) fun e =>
    dC (show cℓ ∈ cℓ :: os by simp) (by rw [← e]; simp)
  have nd₃ : [aℓ,a₁,a₂].Nodup := (List.nodup_append.mp ndR).2.1
  have fa₂ : a₂ = flipEnd' a₁ := eq_flipEnd'_of_name (by rw [ea₂,ea₁]) fun e => by
    rw [e] at nd₃; simp at nd₃
  subst faℓ fa₂
  have ok := regionLabels_ok' [cℓ :: os,[flipEnd' cℓ,a₁,flipEnd' a₁]] [os] labX os [cℓ,flipEnd' cℓ,a₁,flipEnd' a₁] []
    (by
      rw [List.perm_iff_count]; intro z
      simp only [List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
        List.append_nil,List.cons_append,List.nil_append]
      omega)
    (by simp) ndL mate
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (fun _ hx => absurd hx List.not_mem_nil) List.nodup_nil (fun _ hx => absurd hx List.not_mem_nil)
  refine ⟨[os],os,by simp [copyNode,eos,Function.comp_def],ok.1,ok.2,?_,.refl _⟩
  refine .contract cℓ os [a₁,flipEnd' a₁] [] _ ?_
  refine .rotate _ (a₁ :: flipEnd' a₁ :: os) _ _ (by
    have := List.isRotated_append (l := os) (l' := [a₁,flipEnd' a₁])
    simpa using this) ?_
  exact .loop a₁ os [] _ (.refl _)

/-- **The deletion of a lone corner with its COPY node of one leg keeps the drawing plane**
(Lemmas 14.9 and 14.23): on the
port label rows the leg contracts and the host ribbon closes a loop, leaving one empty row. -/
theorem deleteLoneCorner_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓA h : ℕ)
    (sub : [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2)
    (planar : m.toMap.IsPlanar) : (T.deleteLoneCorner m s ℓA h).toMap.IsPlanar := by
  set R := [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h] with hR
  set X := eraseAll m.2.2 R with hX
  have hn : m.2.2.Perm (R ++ X) := (eraseAll_append_perm m.2.2 _ sub).symm.trans List.perm_append_comm
  have hn' : (T.deleteLoneCorner m s ℓA h).2.2.Perm X := by
    have := Macro.replaceRegion_nodes m R [] [ℓA,h] [] X hn
    rw [List.append_nil] at this
    exact this
  refine Macro.isPlanar_of_regionDelete m _ wf R X hn hn' ?_ planar
  intro labR labX hR' hX' ndL mate
  have two : ∀ n ∈ [ℓA,h], 2 ≤ (portList R).count n := by
    intro n hn'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn'
    rcases hn' with rfl | rfl
    · simp [hR,portList,copyNode,cornerNode,List.count_cons]
    · simp [hR,portList,copyNode,cornerNode,List.count_cons]; omega
  have hR'' : labR.map (List.map Prod.fst) = [[ℓA],[ℓA,h,h]] := by
    rw [hR']; simp [hR,copyNode,cornerNode,List.map_map,Function.comp_def]
  obtain ⟨Cr,l₁,rfl,eC,h₁⟩ := List.map_eq_cons_iff.mp hR''
  obtain ⟨Ar,l₂,rfl,eA,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain rfl : l₂ = [] := List.map_eq_nil_iff.mp h₂
  obtain ⟨cℓ,rfl,ecℓ⟩ : ∃ cℓ, Cr = [cℓ] ∧ cℓ.1 = ℓA := by
    match Cr, eC with
    | [cℓ], h => exact ⟨cℓ,rfl,by simpa using h⟩
  obtain ⟨aℓ,a₁,a₂,rfl,eaℓ,ea₁,ea₂⟩ := three_of_map_fst eA
  have ndR : ([cℓ] ++ [aℓ,a₁,a₂]).Nodup := by
    have h := ndL
    rw [List.flatten_append] at h
    simpa using (List.nodup_append.mp h).1
  have dC := List.disjoint_of_nodup_append ndR
  have faℓ : aℓ = flipEnd' cℓ := eq_flipEnd'_of_name (by rw [eaℓ,ecℓ]) fun e =>
    dC (show cℓ ∈ [cℓ] by simp) (by rw [← e]; simp)
  have nd₃ : [aℓ,a₁,a₂].Nodup := (List.nodup_append.mp ndR).2.1
  have fa₂ : a₂ = flipEnd' a₁ := eq_flipEnd'_of_name (by rw [ea₂,ea₁]) fun e => by
    rw [e] at nd₃; simp at nd₃
  subst faℓ fa₂
  refine ⟨fun r b hrb => ?_,?_⟩
  · -- the labels of the rest are closed under mates: the ribbons of the region have both ends in it
    have hm := mate r b (List.mem_flatten.mpr (by
      obtain ⟨row,hrow,hy⟩ := List.mem_flatten.mp hrb
      exact ⟨row,List.mem_append_right _ hrow,hy⟩))
    rw [List.flatten_append,List.mem_append] at hm
    rcases hm with hm | hm
    · exfalso
      have hr : r = ℓA ∨ r = h := by
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,List.nil_append,
          List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with hm | hm | hm | hm
        · left; rw [← ecℓ]; exact (congrArg Prod.fst hm)
        · left; rw [← ecℓ]; simp only [flipEnd'] at hm; exact congrArg Prod.fst hm
        · right; rw [← ea₁]; exact congrArg Prod.fst hm
        · right; rw [← ea₁]; simp only [flipEnd'] at hm; exact congrArg Prod.fst hm
      rcases hr with rfl | rfl
      · exact labX_not_of_two m wf _ _ hn labX hX' r (two r (by simp)) (r,b) hrb rfl
      · exact labX_not_of_two m wf _ _ hn labX hX' r (two r (by simp)) (r,b) hrb rfl
    · exact hm
  · refine .contract cℓ [] [a₁,flipEnd' a₁] [] _ ?_
    exact .loop a₁ [] [] _ (.refl _)

end ReplayTable

end SymPlGH.Record.Direct
