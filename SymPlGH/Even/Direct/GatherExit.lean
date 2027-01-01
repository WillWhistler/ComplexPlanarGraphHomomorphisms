module

public import SymPlGH.Even.Direct.Bigon.BigonSetup
public import SymPlGH.Even.Direct.Route.RouteMemCoupon
public import SymPlGH.Even.Direct.CompletedOwner

/-!
# The exit of a vacuum through the last strip of a stem

Theorem 14.10 and Lemma 14.23: the vacuum `omega_A` is moved across the gate of `A_R` by its transparency (Lemma
14.13), and its wire then crosses that gate at a passage vertex next to the gap. A vacuum of a current of the shore
`!s` is natural for the passage of the strand of the shore `s` (`vacuumNatural`), so the vacuum on a wire `r` is the
vacuum on a new wire `r''` behind a strip of that strand on `r → r''` (`vacExit_region`). The writer
inserts that strip at the corner end of a stem (`exitVac`): the last strip `ℓ → prev` of the stem starts at a new strand
ribbon `x`, the new strip runs from the leg `ℓ` of the corner to `x`, and the vacuum moves to `r''`; the value is kept
(`exitVac_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The last strip `ℓ → prev` of a stem on `y₁ → y₂` and the vacuum `ω` on the wire `r`. -/
def exitOld (s : Bool) (ℓ prev y₁ y₂ ω r : ℕ) : List MacroVertex :=
  [stripNode (T.strip s) ℓ y₁ y₂ prev, (.inl ω,[(r,false)])]

/-- The last strip from the new strand ribbon `x`, the strip `ℓ → x` on the wire `r → r''`, and the vacuum on `r''`. -/
def exitNew (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ) : List MacroVertex :=
  [stripNode (T.strip s) x y₁ y₂ prev,stripNode (T.strip s) ℓ r r'' x,(.inl ω,[(r'',false)])]

/-- **A vacuum crosses the strand of the other shore** (Lemmas 14.13 and 14.23): the last strip of a stem with the
vacuum `ω` of a current of the shore `!s` on the wire `r` is, summed over the new strand ribbon `x` and the new wire
`r''`, the last strip from `x`, a strip `ℓ → x` on `r → r''`, and the vacuum on `r''`. -/
theorem vacExit_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (ℓ prev y₁ y₂ ω r x r'' : ℕ)
    (hω : ω ∈ T.vacua (!s)) (oldR : ∀ a ∈ word r, a.1 ∈ T.oldLetters)
    (wℓ : word ℓ = [(T.L.strand s,false)]) (wprev : word prev = [(T.L.strand s,false)])
    (wx : word x = [(T.L.strand s,false)]) (wy : word y₂ = word y₁) (wr'' : word r'' = word r)
    (xOut : x ∉ [ℓ,prev,y₁,y₂,r,r'']) (r''Out : r'' ∉ [ℓ,prev,y₁,y₂,r]) (c : ℕ → List ℕ)
    (vℓ : Valid T.alphabet.dim (word ℓ) (c ℓ)) (vprev : Valid T.alphabet.dim (word prev) (c prev))
    (vy₁ : Valid T.alphabet.dim (word y₁) (c y₁)) (vy₂ : Valid T.alphabet.dim (word y₂) (c y₂))
    (vr : Valid T.alphabet.dim (word r) (c r)) :
    regionValue T.alphabet ws word [x,r''] (T.exitNew s ℓ prev y₁ y₂ ω r x r'') c =
      regionValue T.alphabet ws word [] (T.exitOld s ℓ prev y₁ y₂ ω r) c := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at xOut r''Out
  obtain ⟨xℓ,xp,xy₁,xy₂,xr,xr''⟩ := xOut
  obtain ⟨r''ℓ,r''p,r''y₁,r''y₂,r''r⟩ := r''Out
  rw [wℓ] at vℓ
  rw [wprev] at vprev
  obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim vℓ
  obtain ⟨j,cj,hj⟩ := valid_single T.alphabet.dim vprev
  rw [T.dim_strand] at hi hj
  have ly₁ : (c y₁).length = (word y₁).length := (valid_length vy₁)
  have ly₂ : (c y₂).length = (word y₁).length := by rw [← wy]; exact valid_length vy₂
  have lr : (c r).length = (word r).length := valid_length vr
  -- the vacuum is natural for the strand of the stem
  have nat := T.vacuumNatural (!s) ω hω (word r) oldR
  rw [Bool.not_not] at nat
  have nat' := T.isNaturalState_alphabet oldR nat
  rw [← T.alphabet_coupon_old (T.vacuaOld _ ω hω)] at nat'
  -- the old region
  have old₁ : vertexTensor T.alphabet ws word c (stripNode (T.strip s) ℓ y₁ y₂ prev) =
      wordBlock T.q (T.pass s) (word y₁) j i (c y₁) (c y₂) :=
    T.vertexTensor_strip ws word c s ℓ y₁ y₂ prev (word y₁) i j (c y₁) (c y₂) wℓ wprev rfl wy ci cj rfl rfl ly₁ ly₂
  have old₂ : vertexTensor T.alphabet ws word c (.inl ω,[(r,false)]) = T.alphabet.coupon ω [] (word r) (c r) [] := by
    simp [vertexTensor,portWord,portColour]
  have rhs : regionValue T.alphabet ws word [] (T.exitOld s ℓ prev y₁ y₂ ω r) c =
      wordBlock T.q (T.pass s) (word y₁) j i (c y₁) (c y₂) * T.alphabet.coupon ω [] (word r) (c r) [] := by
    simp only [regionValue,sumCol,exitOld,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,old₁,old₂]
  rw [rhs]
  unfold regionValue exitNew
  rw [sumCol_cons_single T.alphabet.dim word x _ wx]
  simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  -- each colour of `x`: the vacuum crosses the strip on `r`
  have term : ∀ k : Fin (T.alphabet.dim (T.L.strand s)),
      sumOver T.alphabet.dim (word r'') (fun l =>
        vertexTensor T.alphabet ws word (Function.update (Function.update c x [k.val]) r'' l)
            (stripNode (T.strip s) x y₁ y₂ prev) *
          (vertexTensor T.alphabet ws word (Function.update (Function.update c x [k.val]) r'' l)
              (stripNode (T.strip s) ℓ r r'' x) *
            vertexTensor T.alphabet ws word (Function.update (Function.update c x [k.val]) r'' l)
              (.inl ω,[(r'',false)]))) =
      wordBlock T.q (T.pass s) (word y₁) j k.val (c y₁) (c y₂) *
        (if k.val = i then T.alphabet.coupon ω [] (word r) (c r) [] else 0) := by
    intro k
    have hk : k.val < T.q := by rw [← T.dim_strand s]; exact k.isLt
    rw [wr'']
    have inner : ∀ l, Valid T.alphabet.dim (word r) l →
        vertexTensor T.alphabet ws word (Function.update (Function.update c x [k.val]) r'' l)
            (stripNode (T.strip s) x y₁ y₂ prev) *
          (vertexTensor T.alphabet ws word (Function.update (Function.update c x [k.val]) r'' l)
              (stripNode (T.strip s) ℓ r r'' x) *
            vertexTensor T.alphabet ws word (Function.update (Function.update c x [k.val]) r'' l)
              (.inl ω,[(r'',false)])) =
        wordBlock T.q (T.pass s) (word y₁) j k.val (c y₁) (c y₂) *
          (wordBlock T.q (T.pass s) (word r) k.val i (c r) l * T.alphabet.coupon ω [] (word r) l []) := by
      intro l vl
      set c' := Function.update (Function.update c x [k.val]) r'' l with hc'
      have c'x : c' x = [k.val] := by rw [hc',Function.update_of_ne xr'',Function.update_self]
      have c'r'' : c' r'' = l := by rw [hc',Function.update_self]
      have c'o : ∀ e, e ≠ x → e ≠ r'' → c' e = c e := fun e h₁ h₂ => by
        rw [hc',Function.update_of_ne h₂,Function.update_of_ne h₁]
      have c'ℓ : c' ℓ = [i] := by rw [c'o ℓ (Ne.symm xℓ) (Ne.symm r''ℓ),ci]
      have c'p : c' prev = [j] := by rw [c'o prev (Ne.symm xp) (Ne.symm r''p),cj]
      have c'y₁ : c' y₁ = c y₁ := c'o y₁ (Ne.symm xy₁) (Ne.symm r''y₁)
      have c'y₂ : c' y₂ = c y₂ := c'o y₂ (Ne.symm xy₂) (Ne.symm r''y₂)
      have c'r : c' r = c r := c'o r (Ne.symm xr) (Ne.symm r''r)
      have ll : l.length = (word r).length := valid_length vl
      have e₁ : vertexTensor T.alphabet ws word c' (stripNode (T.strip s) x y₁ y₂ prev) =
          wordBlock T.q (T.pass s) (word y₁) j k.val (c y₁) (c y₂) :=
        T.vertexTensor_strip ws word c' s x y₁ y₂ prev (word y₁) k.val j (c y₁) (c y₂) wx wprev rfl wy c'x c'p c'y₁
          c'y₂ ly₁ ly₂
      have e₂ : vertexTensor T.alphabet ws word c' (stripNode (T.strip s) ℓ r r'' x) =
          wordBlock T.q (T.pass s) (word r) k.val i (c r) l :=
        T.vertexTensor_strip ws word c' s ℓ r r'' x (word r) i k.val (c r) l wℓ wx rfl wr'' c'ℓ c'x c'r c'r'' lr ll
      have e₃ : vertexTensor T.alphabet ws word c' (.inl ω,[(r'',false)]) = T.alphabet.coupon ω [] (word r) l [] := by
        simp [vertexTensor,portWord,portColour,c'r'',wr'']
      rw [e₁,e₂,e₃]
    rw [sumOver_congr T.alphabet.dim (word r) inner,sumOver_mul_left]
    congr 1
    exact nat' i k.val hi hk (c r) vr
  rw [Finset.sum_congr rfl fun k _ => term k]
  rw [Finset.sum_eq_single (⟨i,by rw [T.dim_strand s]; exact hi⟩ : Fin (T.alphabet.dim (T.L.strand s)))
    (fun b _ hb => by simp only [show ¬ (b.val = i) from fun h => hb (Fin.ext h),↓reduceIte,mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **The exit of a vacuum through the last strip of a stem** (Section 14): the last strip `ℓ → prev` on
`y₁ → y₂` is read from the new strand ribbon `x`, the strip `ℓ → x` on the wire `r → r''` is inserted at the corner, and
the vacuum `ω` moves from `r` to `r''`; `x` reads the word of `ℓ` and `r''` the word of `r`. -/
def exitVac (m : Macro) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ) : Macro :=
  m.replaceRegion (T.exitOld s ℓ prev y₁ y₂ ω r) (T.exitNew s ℓ prev y₁ y₂ ω r x r'') []
    [(x,m.address ℓ),(r'',m.address r)]

/-- The new nodes of the exit are two strips of the shore `s` and the vacuum on the new wire. -/
theorem mem_exitNew {s : Bool} {ℓ prev y₁ y₂ ω r x r'' : ℕ} {v : MacroVertex}
    (hv : v ∈ T.exitNew s ℓ prev y₁ y₂ ω r x r'') :
    (∃ a b c d, v = stripNode (T.strip s) a b c d) ∨ v = (.inl ω,[(r'',false)]) := by
  simp only [exitNew,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact Or.inl ⟨_,_,_,_,rfl⟩
  · exact Or.inl ⟨_,_,_,_,rfl⟩
  · exact Or.inr rfl

/-- **The exit keeps the value, well-formedness, the other nodes and the words** (Section 14). -/
theorem exitVac_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ prev y₁ y₂ ω r x r'' : ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (T.exitOld s ℓ prev y₁ y₂ ω r ++ X)) (hω : ω ∈ T.vacua (!s))
    (oldR : ∀ a ∈ macroWord m r, a.1 ∈ T.oldLetters) (wℓ : macroWord m ℓ = [(T.L.strand s,false)])
    (wprev : macroWord m prev = [(T.L.strand s,false)]) (wy : macroWord m y₂ = macroWord m y₁)
    (new : ∀ e ∈ [x,r''], e ∉ m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') ∧
      (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').WellFormed ∧
      (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').2.2.Perm (X ++ T.exitNew s ℓ prev y₁ y₂ ω r x r'') ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∈ (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').2.1.map Prod.fst ∧
        macroWord (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') e = macroWord m e) ∧
      (∀ e ∈ (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ [x,r'']) ∧
      macroWord (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') x = [(T.L.strand s,false)] ∧
      macroWord (T.exitVac m s ℓ prev y₁ y₂ ω r x r'') r'' = macroWord m r ∧
      (T.exitVac m s ℓ prev y₁ y₂ ω r x r'').1 = m.1 := by
  set R := T.exitOld s ℓ prev y₁ y₂ ω r with hR
  set R' := T.exitNew s ℓ prev y₁ y₂ ω r x r'' with hR'
  set fr : List (ℕ × ℕ) := [(x,m.address ℓ),(r'',m.address r)] with hfr
  have m'eq : T.exitVac m s ℓ prev y₁ y₂ ω r x r'' = m.replaceRegion R R' [] fr := rfl
  rw [m'eq]
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have inR : ∀ v ∈ R, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have port_in : ∀ v ∈ R, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v (inR v hv) p hp
  have sIn : ∀ e ∈ [ℓ,y₁,prev,y₂], e ∈ m.2.1.map Prod.fst := by
    intro e he
    have hp : e ∈ (stripNode (T.strip s) ℓ y₁ y₂ prev).2.map Prod.fst := by simpa [stripNode] using he
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact port_in _ (by simp [hR,exitOld]) p hp'
  have rIn : r ∈ m.2.1.map Prod.fst := port_in (.inl ω,[(r,false)]) (by simp [hR,exitOld]) (r,false) (by simp)
  have ℓIn : ℓ ∈ m.2.1.map Prod.fst := sIn ℓ (by simp)
  have frNames : fr.map Prod.fst = [x,r''] := rfl
  have ndFr : (fr.map Prod.fst).Nodup := by rw [frNames]; simp [xr'']
  have xNew : x ∉ m.2.1.map Prod.fst := new x (by simp)
  have r''New : r'' ∉ m.2.1.map Prod.fst := new r'' (by simp)
  have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∈ (m.replaceRegion R R' [] fr).2.1.map Prod.fst ∧
      macroWord (m.replaceRegion R R' [] fr) e = macroWord m e := fun e he =>
    Macro.keep_replaceRegion m R R' [] fr e he (by simp) (by rw [frNames]; exact fun h => new e h he)
  have wFr : ∀ q ∈ fr, macroWord (m.replaceRegion R R' [] fr) q.1 = m.1.word q.2 := fun q hq =>
    macroWord_replaceRegion_fresh m R R' [] fr ndFr q.1 q.2 hq fun h =>
      absurd h (new q.1 (by rw [← frNames]; exact List.mem_map_of_mem hq))
  have wx : macroWord (m.replaceRegion R R' [] fr) x = [(T.L.strand s,false)] := by
    rw [wFr (x,m.address ℓ) (by simp [hfr])]; exact wℓ
  have wr'' : macroWord (m.replaceRegion R R' [] fr) r'' = macroWord m r := wFr (r'',m.address r) (by simp [hfr])
  -- the names of the region
  have away : ∀ e ∈ [x,r''], e ∉ [ℓ,y₁,prev,y₂,r] := by
    intro e he h
    rcases List.mem_cons.mp h with h | h
    · exact new e he (h ▸ ℓIn)
    · rcases List.mem_cons.mp h with h | h
      · exact new e he (h ▸ sIn y₁ (by simp))
      · rcases List.mem_cons.mp h with h | h
        · exact new e he (h ▸ sIn prev (by simp))
        · rcases List.mem_cons.mp h with h | h
          · exact new e he (h ▸ sIn y₂ (by simp))
          · rw [List.mem_singleton] at h
            exact new e he (h ▸ rIn)
  have portsR : (portList R).Perm ([] ++ ([] ++ [ℓ,y₁,prev,y₂,r])) := by
    simp [hR,exitOld,portList,stripNode]
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ [ℓ,y₁,prev,y₂,r])) := by
    rw [frNames,List.perm_iff_count]; intro z
    simp only [hR',exitNew,portList,stripNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.append_nil,List.cons_append,List.nil_append,List.count_cons,List.count_nil]
    omega
  have wf' := m.wellFormed_replaceRegion_ports wf R R' [] fr sub [ℓ,y₁,prev,y₂,r] portsR portsR' List.nodup_nil ndFr
    (by simp) (by rw [frNames]; exact away) (fun e he h => absurd h (new e (by rwa [frNames] at he)))
    (fun q hq => by
      simp only [hfr,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact m.address_lt wf ℓ ℓIn
      · exact m.address_lt wf r rIn)
    (by simp [hR',exitNew,stripNode])
  refine ⟨?_,wf',Macro.replaceRegion_nodes m R R' [] fr X hn,keep,fun e he => ?_,wx,wr'',rfl⟩
  · rw [← one_mul (macroDenote T.alphabet (m.replaceRegion R R' [] fr))]
    refine macroDenote_replaceRegion T.alphabet m R R' [] fr 1 sub wf.names (by simp) List.nodup_nil
      (fun e he h => absurd h (new e (by rwa [frNames] at he))) ndFr
      (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
        by simp⟩)
      (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
        recipe hr) ?_
    intro c valid
    have v' : ∀ e ∈ m.2.1.map Prod.fst, Valid T.alphabet.dim (macroWord m e) (c e) := fun e he =>
      valid e (List.mem_filter.mpr ⟨he,by simp⟩)
    have kw : ∀ e ∈ m.2.1.map Prod.fst, macroWord (m.replaceRegion R R' [] fr) e = macroWord m e :=
      fun e he => (keep e he).2
    rw [one_mul,frNames]
    have congr₁ : regionValue T.alphabet m.1 (macroWord m) [] R c =
        regionValue T.alphabet m.1 (macroWord (m.replaceRegion R R' [] fr)) [] R c := by
      refine (regionValue_congr_word T.alphabet m.1 _ _ [] R (fun e he => ?_) c).symm
      rcases he with he | he
      · simp at he
      · exact kw e (by
          have : e ∈ [ℓ,y₁,prev,y₂,r] := portsR.subset (by simpa using he)
          rcases List.mem_cons.mp this with h | h
          · exact h ▸ ℓIn
          · rcases List.mem_cons.mp h with h | h
            · exact h ▸ sIn y₁ (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact h ▸ sIn prev (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact h ▸ sIn y₂ (by simp)
                · rw [List.mem_singleton] at h; exact h ▸ rIn)
    rw [congr₁]
    have y₁In := sIn y₁ (by simp)
    have y₂In := sIn y₂ (by simp)
    have pIn := sIn prev (by simp)
    refine (T.vacExit_region s m.1 (macroWord (m.replaceRegion R R' [] fr)) ℓ prev y₁ y₂ ω r x r'' hω
      (by rw [kw r rIn]; exact oldR) (by rw [kw ℓ ℓIn]; exact wℓ) (by rw [kw prev pIn]; exact wprev) wx
      (by rw [kw y₂ y₂In,kw y₁ y₁In]; exact wy) (by rw [wr'',kw r rIn]) ?_ ?_ c
      (by rw [kw ℓ ℓIn]; exact v' ℓ ℓIn) (by rw [kw prev pIn]; exact v' prev pIn)
      (by rw [kw y₁ y₁In]; exact v' y₁ y₁In) (by rw [kw y₂ y₂In]; exact v' y₂ y₂In)
      (by rw [kw r rIn]; exact v' r rIn)).symm
    · intro h
      have hx := away x (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h hx
      rcases h with h | h | h | h | h | h
      · exact hx (Or.inl h)
      · exact hx (Or.inr (Or.inr (Or.inl h)))
      · exact hx (Or.inr (Or.inl h))
      · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hx (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact xr'' h
    · intro h
      have hr := away r'' (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h hr
      rcases h with h | h | h | h | h
      · exact hr (Or.inl h)
      · exact hr (Or.inr (Or.inr (Or.inl h)))
      · exact hr (Or.inr (Or.inl h))
      · exact hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rcases Macro.names_replaceRegion_sub m R R' [] fr e he with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [frNames] at h)

end ReplayTable

end SymPlGH.Record.Direct
