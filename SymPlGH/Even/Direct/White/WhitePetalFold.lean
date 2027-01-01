module

public import SymPlGH.Even.Direct.White.WhitePetalLoop
public import SymPlGH.Even.Direct.Table.TableFolds
public import SymPlGH.Even.Direct.NaturalStrip
public import SymPlGH.Even.Direct.IslandRecipe

/-!
# The folded hub tensor on the drawing

See Section 14. After the loop of Lemma 14.11
has formed, the loop strand leaves the COPY node of the hub at the colour `x`, crosses the boundary of the old-only
interior of the petal on one strip of the loop word `Y'`, and comes back to the COPY node at the same colour. The
interior, read from the loop strip, is `ψ' = L ω_N` with `L` natural for the passage of the strand of the hub; the
loop is the diagonal block `T_(xx)` of the passage of `Y'` applied to `ψ'`.

* `vacuumFold_region`: the loop strand closed around the vacuum `ω_N` alone is the decoder `d_(N^v)` at the hub
  colour times the scale `d_Q^(1/2)` (Section 14, the table law `vacuumFold`), and the decoder, a graft at the hub, is
  kept
  on the host just before the bare corner `P_x` of the hub (`f_x P_x = j_L(f) P_x`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The node of a vacuum of a current on its one ribbon, read as stored. -/
def vacuumNode (ω r : ℕ) : MacroVertex := (.inl ω,[(r,false)])

/-- The sum over a one-letter word is the sum over the dimension of the letter. -/
theorem sumOver_oneLetter {K : Type} [CommRing K] (dim : ℕ → ℕ) (a : Letter) (f : List ℕ → K) :
    sumOver dim [a] f = ∑ i : Fin (dim a.1), f [i.val] := rfl

/-- A valid index list for a one-letter word is a single index below the dimension. -/
theorem valid_single_letter {dim : ℕ → ℕ} {a : Letter} {l : List ℕ} (valid : Valid dim [a] l) :
    ∃ i, l = [i] ∧ i < dim a.1 := by
  rcases valid with _ | ⟨hi,_ | _⟩
  exact ⟨_,rfl,hi⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The vertex tensor of a vacuum node is the vacuum coupon. -/
theorem vertexTensor_vacuum {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) (ws : WordProgram) (word : ℕ → Word)
    (c : ℕ → List ℕ) (r : ℕ) :
    vertexTensor T.alphabet ws word c (vacuumNode ω r) = T.old.coupon ω [] (word r) (c r) [] := by
  unfold vertexTensor vacuumNode
  simp only [List.flatMap_cons,List.flatMap_nil,portWord,portColour,Bool.false_eq_true,↓reduceIte,List.append_nil]
  rw [T.alphabet_coupon_vacuum hω]

/-- **The loop closed around the vacuum is the decoder at the hub** (Section 14). The COPY node on
`ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)` (the hub, its legs `la` and `ℓ₁` the two ends of the loop), the strip of the loop from
`la` to `ℓ₁` on the one-letter word `[(N, true)]` with its `Y out` on the vacuum `ω_N` (ribbon `r`) and its `Y in` on
`r'`, and the bare corner `(ℓ₂; a → b)` of the hub, summed over `ℓ₁`, `la` and `r`, equal `d_Q^(1/2)` times the COPY node
on `ℓ₂ :: (X₁ ++ X₂)` with the decoder `d_(N^v)` reading `r'` on its leg `ℓd` and the corners `(ℓd; a → h)` and
`(ℓ₂; h → b)`, summed over `ℓd` and `h`. -/
theorem vacuumFold_region (s : Bool) (X : T.FoldedExtraction) (ω : ℕ) (hω : ω ∈ T.vacua s)
    (ws : WordProgram) (word : ℕ → Word) (ℓ₁ ℓ₂ la r' r ℓd h a b : ℕ) (X₁ X₂ : List ℕ)
    (distinct : [ℓ₁,la,r,ℓd,h,r',ℓ₂,a,b].Nodup) (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,r,ℓd,h])
    (w₁ : word ℓ₁ = [(T.L.strand s,false)]) (wla : word la = [(T.L.strand s,false)])
    (w₂ : word ℓ₂ = [(T.L.strand s,false)]) (wd : word ℓd = [(T.L.strand s,false)])
    (wr : word r = [(X.vacLetter ω,true)]) (wr' : word r' = [(X.vacLetter ω,true)])
    (wa : word a = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) (wh : word h = [(T.L.host,false)])
    (c : ℕ → List ℕ) (v₂ : Valid T.alphabet.dim (word ℓ₂) (c ℓ₂)) (vr' : Valid T.alphabet.dim (word r') (c r'))
    (va : Valid T.alphabet.dim (word a) (c a)) (vb : Valid T.alphabet.dim (word b) (c b)) :
    regionValue T.alphabet ws word [ℓ₁,la,r]
        [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)),stripNode (T.strip s) la r' r ℓ₁,vacuumNode ω r,
          cornerNode (T.L.corner s) ℓ₂ a b] c =
      (X.vacScale ω : K) * regionValue T.alphabet ws word [ℓd,h]
        [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),decoderNode (X.vacDecoder ω) r' ℓd,cornerNode (T.L.corner s) ℓd a h,
          cornerNode (T.L.corner s) ℓ₂ h b] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4,n5,n6,n7,n8⟩,⟨m1,m2,m3,m4,m5,m6,m7⟩,⟨k1,k2,k3,k4,k5,k6⟩,⟨j1,j2,j3,j4,j5⟩,
    ⟨i1,i2,i3,i4⟩,⟨g1,g2,g3⟩,⟨f1,f2⟩,e1⟩ := distinct
  obtain ⟨x,cx,hx⟩ := valid_single T.alphabet.dim (w₂ ▸ v₂)
  obtain ⟨n',cn',hn'⟩ := valid_single_letter (wr' ▸ vr')
  obtain ⟨a₀,ca,ha⟩ := valid_single T.alphabet.dim (wa ▸ va)
  obtain ⟨b₀,cb,hb⟩ := valid_single T.alphabet.dim (wb ▸ vb)
  have xq : x < T.q := (dim_strand T s) ▸ hx
  have member := X.decoderMem s ω hω
  have keep : ∀ (Y : List ℕ), (∀ e ∈ Y, e ∉ [ℓ₁,la,r,ℓd,h]) → ∀ (f : ℕ → List ℕ),
      (∀ e, e ≠ ℓ₁ → e ≠ la → e ≠ r → e ≠ ℓd → e ≠ h → f e = c e) → Y.flatMap f = Y.flatMap c := by
    intro Y hY f hf
    refine List.flatMap_congr fun e he => hf e ?_ ?_ ?_ ?_ ?_ <;> intro h' <;> exact hY e he (by simp [h'])
  have k₁ := keep X₁ fun e he => apart e (List.mem_append_left _ he)
  have k₂ := keep X₂ fun e he => apart e (List.mem_append_right _ he)
  -- the left side
  have left : regionValue T.alphabet ws word [ℓ₁,la,r]
      [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)),stripNode (T.strip s) la r' r ℓ₁,vacuumNode ω r,
        cornerNode (T.L.corner s) ℓ₂ a b] c =
      (if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) *
        ((X.vacScale ω : K) * T.old.coupon (X.vacDecoder ω) [] [(X.vacLetter ω,true),(T.L.strand s,false)] [n',x] [] *
          (if s then cornerQEntry T.H [x,a₀,b₀] else cornerPEntry [x,a₀,b₀])) := by
    unfold regionValue
    rw [sumCol_cons_single T.alphabet.dim word ℓ₁ _ w₁,Finset.sum_congr rfl fun i _ => by
      rw [sumCol_cons_single T.alphabet.dim word la _ wla]]
    simp only [sumCol,wr,sumOver_oneLetter,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have term : ∀ (i j : Fin (T.alphabet.dim (T.L.strand s))) (n : Fin (T.alphabet.dim (X.vacLetter ω))),
        vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ℓ₁ [i.val]) la [j.val]) r [n.val])
            (copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂))) *
          (vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ℓ₁ [i.val]) la [j.val]) r [n.val])
              (stripNode (T.strip s) la r' r ℓ₁) *
            (vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ℓ₁ [i.val]) la [j.val]) r [n.val])
                (vacuumNode ω r) *
              vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ℓ₁ [i.val]) la [j.val]) r [n.val])
                (cornerNode (T.L.corner s) ℓ₂ a b))) =
        (if AllEqual (i.val :: x :: (X₁.flatMap c ++ j.val :: X₂.flatMap c)) then (1 : K) else 0) *
          (wordBlock T.q (T.pass s) [(X.vacLetter ω,true)] i.val j.val [n'] [n.val] *
            (T.old.coupon ω [] [(X.vacLetter ω,true)] [n.val] [] *
              (if s then cornerQEntry T.H [x,a₀,b₀] else cornerPEntry [x,a₀,b₀]))) := by
      intro i j n
      set c' := Function.update (Function.update (Function.update c ℓ₁ [i.val]) la [j.val]) r [n.val] with hc'
      have c'₁ : c' ℓ₁ = [i.val] := by simp [hc',n2,n1]
      have c'la : c' la = [j.val] := by simp [hc',m1]
      have c'r : c' r = [n.val] := by simp [hc']
      have c'r' : c' r' = [n'] := by simp [hc',Ne.symm n5,Ne.symm m4,Ne.symm k3,cn']
      have c'₂ : c' ℓ₂ = [x] := by simp [hc',Ne.symm n6,Ne.symm m5,Ne.symm k4,cx]
      have c'a : c' a = [a₀] := by simp [hc',Ne.symm n7,Ne.symm m6,Ne.symm k5,ca]
      have c'b : c' b = [b₀] := by simp [hc',Ne.symm n8,Ne.symm m7,Ne.symm k6,cb]
      have c'X₁ : X₁.flatMap c' = X₁.flatMap c := k₁ c' fun e e1 e2 e3 _ _ => by simp [hc',e1,e2,e3]
      have c'X₂ : X₂.flatMap c' = X₂.flatMap c := k₂ c' fun e e1 e2 e3 _ _ => by simp [hc',e1,e2,e3]
      rw [vertexTensor_copyNode T.physical,
        T.vertexTensor_strip ws word c' s la r' r ℓ₁ [(X.vacLetter ω,true)] j.val i.val [n'] [n.val] wla w₁ wr' wr
          c'la c'₁ c'r' c'r rfl rfl,
        T.vertexTensor_vacuum hω ws word c' r,vertexTensor_corner T s ws word c' ℓ₂ a b]
      simp only [List.flatMap_cons,List.flatMap_append,c'₁,c'₂,c'la,c'r,c'a,c'b,c'X₁,c'X₂,wr,List.singleton_append,
        List.cons_append,List.nil_append]
    have ind : ∀ i j : ℕ, (if AllEqual (i :: x :: (X₁.flatMap c ++ j :: X₂.flatMap c)) then (1 : K) else 0) =
        if i = x then (if j = x then (if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) else 0)
        else 0 := by
      intro i j
      by_cases hi : i = x <;> by_cases hj : j = x <;>
        simp [allEqual_cons_cons_iff,ReplayTable.allEqual_cons_middle_iff,hi,hj]
    simp only [term,ind]
    rw [sum_fin_single x hx _ fun i hi => by simp [hi]]
    simp only [↓reduceIte]
    rw [sum_fin_single x hx _ fun j hj => by simp [hj]]
    simp only [↓reduceIte]
    have wb : ∀ n : ℕ, wordBlock T.q (T.pass s) [(X.vacLetter ω,true)] x x [n'] [n] =
        T.pass s (X.vacLetter ω,true) x x n' n := by
      intro n
      simp only [wordBlock,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_eq_single ⟨x,xq⟩ (fun k _ hk => by
        have : ¬ x = k.val := fun e => hk (Fin.ext e.symm)
        simp [this]) (by simp)]
      simp
    simp only [wb]
    have old := X.letterOld s ω hω
    have hn'' : n' < T.old.dim (X.vacLetter ω) := T.dim_old old ▸ hn'
    have conv : ∀ f : ℕ → K, ∑ n : Fin (T.alphabet.dim (X.vacLetter ω)), f n.val =
        ∑ n : Fin (T.old.dim (X.vacLetter ω)), f n.val := by
      intro f; rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range f,T.dim_old old]
    rw [conv (fun n => (if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) *
      (T.pass s (X.vacLetter ω,true) x x n' n * (T.old.coupon ω [] [(X.vacLetter ω,true)] [n] [] *
        (if s then cornerQEntry T.H [x,a₀,b₀] else cornerPEntry [x,a₀,b₀]))))]
    have fold := X.vacuumFold s ω hω x xq n' hn''
    simp only [PhysicalLabels.strand] at fold ⊢
    rw [← fold,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [left]
  -- the right side
  unfold regionValue
  rw [sumCol_cons_single T.alphabet.dim word ℓd _ wd]
  simp only [sumCol,wh,sumOver,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have termR : ∀ (y : Fin (T.alphabet.dim (T.L.strand s))) (m : Fin (T.alphabet.dim T.L.host)),
      vertexTensor T.alphabet ws word (Function.update (Function.update c ℓd [y.val]) h [m.val])
          (copyNode T.L (ℓ₂ :: (X₁ ++ X₂))) *
        (vertexTensor T.alphabet ws word (Function.update (Function.update c ℓd [y.val]) h [m.val])
            (decoderNode (X.vacDecoder ω) r' ℓd) *
          (vertexTensor T.alphabet ws word (Function.update (Function.update c ℓd [y.val]) h [m.val])
              (cornerNode (T.L.corner s) ℓd a h) *
            vertexTensor T.alphabet ws word (Function.update (Function.update c ℓd [y.val]) h [m.val])
              (cornerNode (T.L.corner s) ℓ₂ h b))) =
      (if s then cornerQEntry T.H [y.val,a₀,m.val] else cornerPEntry [y.val,a₀,m.val]) *
        ((if s then cornerQEntry T.H [x,m.val,b₀] else cornerPEntry [x,m.val,b₀]) *
          ((if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) *
            T.old.coupon (X.vacDecoder ω) [] [(X.vacLetter ω,true),(T.L.strand s,false)] [n',y.val] [])) := by
    intro y m
    set c' := Function.update (Function.update c ℓd [y.val]) h [m.val] with hc'
    have c'd : c' ℓd = [y.val] := by simp [hc',j1]
    have c'h : c' h = [m.val] := by simp [hc']
    have c'r' : c' r' = [n'] := by simp [hc',Ne.symm i1,Ne.symm j2,cn']
    have c'₂ : c' ℓ₂ = [x] := by simp [hc',Ne.symm i2,Ne.symm j3,cx]
    have c'a : c' a = [a₀] := by simp [hc',Ne.symm i3,Ne.symm j4,ca]
    have c'b : c' b = [b₀] := by simp [hc',Ne.symm i4,Ne.symm j5,cb]
    have c'X₁ : X₁.flatMap c' = X₁.flatMap c := k₁ c' fun e _ _ _ e4 e5 => by simp [hc',e4,e5]
    have c'X₂ : X₂.flatMap c' = X₂.flatMap c := k₂ c' fun e _ _ _ e4 e5 => by simp [hc',e4,e5]
    rw [vertexTensor_copyNode T.physical,T.vertexTensor_decoder member ws word c' r' ℓd,
      vertexTensor_corner T s ws word c' ℓd a h,vertexTensor_corner T s ws word c' ℓ₂ h b]
    simp only [List.flatMap_cons,List.flatMap_append,c'd,c'h,c'r',c'₂,c'a,c'b,c'X₁,c'X₂,wr',wd,List.singleton_append,
      List.cons_append,List.nil_append]
    ring
  simp only [termR]
  have pairs : ∀ y : Fin (T.alphabet.dim (T.L.strand s)),
      ∑ m : Fin (T.alphabet.dim T.L.host),
        (if s then cornerQEntry T.H [y.val,a₀,m.val] else cornerPEntry [y.val,a₀,m.val]) *
          ((if s then cornerQEntry T.H [x,m.val,b₀] else cornerPEntry [x,m.val,b₀]) *
            ((if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) *
              T.old.coupon (X.vacDecoder ω) [] [(X.vacLetter ω,true),(T.L.strand s,false)] [n',y.val] [])) =
        if y.val = x then (if s then cornerQEntry T.H [y.val,a₀,b₀] else cornerPEntry [y.val,a₀,b₀]) *
          ((if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) *
            T.old.coupon (X.vacDecoder ω) [] [(X.vacLetter ω,true),(T.L.strand s,false)] [n',y.val] []) else 0 :=
    fun y => corner_pair_sum T s y.val x a₀ b₀ ((dim_strand T s) ▸ y.isLt) xq _
  simp only [pairs]
  rw [sum_fin_single x hx _ fun y hy => by simp [hy]]
  simp only [↓reduceIte]
  ring


/-- **Renaming the ports of a region** keeps its value, read through the renaming: when the renaming fixes the
internal ribbons, sends no other ribbon onto them, and keeps the words. -/
theorem regionValue_map_rename (ws : WordProgram) (word : ℕ → Word) (σ : ℕ → ℕ) (words : ∀ e, word (σ e) = word e) :
    ∀ (IO : List ℕ) (O : List MacroVertex) (c : ℕ → List ℕ), (∀ e ∈ IO, σ e = e) →
      (∀ x e, e ∈ IO → σ x = e → x = e) →
      regionValue T.alphabet ws word IO (O.map (renameNode σ)) c =
        regionValue T.alphabet ws word IO O (fun e => c (σ e))
  | [], O, c, _, _ => by
      unfold regionValue
      simp only [sumCol,List.map_map]
      congr 1
      exact List.map_congr_left fun v _ => vertexTensor_rename T.alphabet ws word word (fun e => c (σ e)) c v words
        fun _ => rfl
  | e :: IO, O, c, fix, pre => by
      unfold regionValue
      simp only [sumCol]
      refine sumOver_congr _ _ fun l _ => ?_
      have ih := regionValue_map_rename ws word σ words IO O (Function.update c e l)
        (fun e' he' => fix e' (List.mem_cons_of_mem _ he'))
        (fun x e' he' hx => pre x e' (List.mem_cons_of_mem _ he') hx)
      unfold regionValue at ih
      rw [ih]
      congr 1
      funext x
      by_cases hx : x = e
      · subst hx; rw [fix x List.mem_cons_self]; simp
      · have : σ x ≠ e := fun h => hx (pre x e List.mem_cons_self h)
        simp [Function.update_of_ne hx,Function.update_of_ne this]

/-- The renaming of the interior when the loop leaves it: the loop ribbon `u` goes to the outer ribbon `vo`, the
vacuum ribbon `r` to the new input ribbon `rs`. -/
def foldRename (u vo r rs : ℕ) (e : ℕ) : ℕ := if e = u then vo else if e = r then rs else e

/-- **The folded hub tensor on the drawing** (Section 14). The COPY node of the hub with the two ends
`la`, `ℓ₁` of the loop, the loop strip from `la` to `ℓ₁` (its `Y out` on the interior at `u`, its `Y in` on the outer
ribbon `vo`), the interior `O` over its internal ribbons `IO` with its input `r` on the vacuum `ω_N`, and the bare
corner `(ℓ₂; a → b)` of the hub, equal `d_Q^(1/2)` times the COPY node without the loop, the interior renamed
(`u ↦ vo`, `r ↦ rs`), the decoder `d_(N^v)` reading `rs` on its leg `ℓd`, and the corners `(ℓd; a → h)`, `(ℓ₂; h → b)`,
when the interior is natural for the passage of the strand of the hub (`ψ' = L ω_N` with `L` natural). -/
theorem foldLoop_region (s : Bool) (X : T.FoldedExtraction) (ω : ℕ) (hω : ω ∈ T.vacua s)
    (ws : WordProgram) (word : ℕ → Word) (ℓ₁ ℓ₂ la u vo r rs ℓd h a b : ℕ) (X₁ X₂ IO : List ℕ)
    (O : List MacroVertex) (Y : Word)
    (distinct : [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b]) (ioNd : IO.Nodup)
    (oPorts : ∀ e ∈ portList O, e ∈ IO ∨ e = u ∨ e = r)
    (w₁ : word ℓ₁ = [(T.L.strand s,false)]) (wla : word la = [(T.L.strand s,false)])
    (w₂ : word ℓ₂ = [(T.L.strand s,false)]) (wd : word ℓd = [(T.L.strand s,false)])
    (wr : word r = [(X.vacLetter ω,true)]) (wrs : word rs = [(X.vacLetter ω,true)])
    (wu : word u = Y) (wvo : word vo = Y) (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (wa : word a = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) (wh : word h = [(T.L.host,false)])
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass s) [(X.vacLetter ω,true)] Y
      (fun y x => regionValue T.alphabet ws word IO O (Function.update (Function.update c u y) r x)))
    (c : ℕ → List ℕ) (v₂ : Valid T.alphabet.dim (word ℓ₂) (c ℓ₂)) (vvo : Valid T.alphabet.dim (word vo) (c vo))
    (va : Valid T.alphabet.dim (word a) (c a)) (vb : Valid T.alphabet.dim (word b) (c b)) :
    regionValue T.alphabet ws word ([ℓ₁,la,r] ++ ([u] ++ IO))
        ([copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)),vacuumNode ω r,cornerNode (T.L.corner s) ℓ₂ a b] ++
          (stripNode (T.strip s) la vo u ℓ₁ :: O)) c =
      (X.vacScale ω : K) * regionValue T.alphabet ws word (([rs] ++ IO) ++ [ℓd,h])
        (O.map (renameNode (foldRename u vo r rs)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),
          decoderNode (X.vacDecoder ω) rs ℓd,cornerNode (T.L.corner s) ℓd a h,cornerNode (T.L.corner s) ℓ₂ h b]) c := by
  -- the distinctness facts used below
  have sub₁ : [ℓ₁,la,r,ℓd,h,rs,ℓ₂,a,b].Sublist [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b] :=
    ((((((List.Sublist.refl [ℓ₂,a,b]).cons vo).cons_cons rs).cons_cons h).cons_cons ℓd).cons u).cons_cons r
      |>.cons_cons la |>.cons_cons ℓ₁
  have ndFold : [ℓ₁,la,r,ℓd,h,rs,ℓ₂,a,b].Nodup := distinct.sublist sub₁
  have sub₂ : [ℓ₁,la,r,u,rs,vo].Sublist [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b] :=
    ((((((((List.nil_sublist [ℓ₂,a,b]).cons_cons vo).cons_cons rs).cons h).cons ℓd).cons_cons u).cons_cons r).cons_cons
      la).cons_cons ℓ₁
  have ndNat : [la,ℓ₁,r,rs,vo,u].Nodup := by
    refine (List.Perm.nodup_iff ?_).mp (distinct.sublist sub₂)
    rw [List.perm_iff_count]; intro v
    simp only [List.count_cons,List.count_nil]; omega
  set σ := foldRename u vo r rs with hσ
  have ur : u ≠ r := fun e => by simp [e] at distinct
  have vors : vo ≠ rs := fun e => by simp [e] at distinct
  have σu : σ u = vo := by simp [hσ,foldRename]
  have σr : σ r = rs := by simp [hσ,foldRename,Ne.symm ur]
  have σfix : ∀ e, e ≠ u → e ≠ r → σ e = e := fun e h₁ h₂ => by simp [hσ,foldRename,h₁,h₂]
  have words : ∀ e, word (σ e) = word e := by
    intro e
    by_cases e1 : e = u
    · rw [e1,σu,wu,wvo]
    · by_cases e2 : e = r
      · rw [e2,σr,wr,wrs]
      · rw [σfix e e1 e2]
  have ioNe : ∀ e ∈ IO, ∀ x ∈ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b], e ≠ x := fun e he x hx h' => ioApart e he (h' ▸ hx)
  have ioFix : ∀ e ∈ IO, σ e = e := fun e he => σfix e (ioNe e he u (by simp)) (ioNe e he r (by simp))
  have ioPre : ∀ x e, e ∈ IO → σ x = e → x = e := by
    intro x e he hx
    by_cases e1 : x = u
    · rw [e1,σu] at hx; exact absurd hx.symm (ioNe e he vo (by simp))
    · by_cases e2 : x = r
      · rw [e2,σr] at hx; exact absurd hx.symm (ioNe e he rs (by simp))
      · rwa [σfix x e1 e2] at hx
  -- the interior after the renaming
  have renamed : ∀ c' : ℕ → List ℕ, regionValue T.alphabet ws word IO (O.map (renameNode σ)) c' =
      regionValue T.alphabet ws word IO O (fun e => c' (σ e)) := fun c' =>
    T.regionValue_map_rename ws word σ words IO O c' ioFix ioPre
  have portsσ : ∀ x ∈ portList (O.map (renameNode σ)), x ∈ IO ∨ x = vo ∨ x = rs := by
    intro x hx
    simp only [portList,List.flatMap_map,renameNode,List.map_map,Function.comp_def,List.mem_flatMap,
      List.mem_map] at hx
    obtain ⟨v,hv,p,hp,rfl⟩ := hx
    rcases oPorts p.1 (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩) with h' | h' | h'
    · exact Or.inl (by rw [ioFix _ h']; exact h')
    · exact Or.inr (Or.inl (by rw [h',σu]))
    · exact Or.inr (Or.inr (by rw [h',σr]))
  have agreeO : ∀ (c₁ c₂ : ℕ → List ℕ), (∀ e ∈ IO, c₁ e = c₂ e) → c₁ u = c₂ u → c₁ r = c₂ r →
      regionValue T.alphabet ws word IO O c₁ = regionValue T.alphabet ws word IO O c₂ := by
    intro c₁ c₂ hIO hu hr
    refine regionValue_eq_of_agree T.alphabet ws word O IO c₂ c₁ fun e he hp => ?_
    rcases oPorts e hp with h' | h' | h'
    · exact absurd h' he
    · rw [h']; exact hu
    · rw [h']; exact hr
  -- step 1: the loop strip passes the interior onto its input (Lemma 14.11, the naturality of `L`)
  set R := [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)),vacuumNode ω r,cornerNode (T.L.corner s) ℓ₂ a b] with hR
  have portsR : ∀ v ∈ R, ∀ e ∈ v.2.map Prod.fst, e ∈ [ℓ₁,la,r,ℓ₂,a,b] ∨ e ∈ X₁ ++ X₂ := by
    intro v hv e hp
    simp only [hR,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · simp only [copyNode,List.map_map,Function.comp_def,List.map_id',List.mem_cons,List.mem_append] at hp
      rcases hp with h' | h' | h' | h' | h'
      · exact Or.inl (by simp [h'])
      · exact Or.inl (by simp [h'])
      · exact Or.inr (List.mem_append_left _ h')
      · exact Or.inl (by simp [h'])
      · exact Or.inr (List.mem_append_right _ h')
    · simp only [vacuumNode,List.map_cons,List.map_nil,List.mem_singleton] at hp
      exact Or.inl (by simp [hp])
    · simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h' | h' | h' <;> exact Or.inl (by simp [h'])
  have uS : u ∉ [ℓ₁,la,r,ℓ₂,a,b] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (h' | h' | h' | h' | h' | h') <;> simp [h'] at distinct
  have rsS : rs ∉ [ℓ₁,la,r,ℓ₂,a,b] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (h' | h' | h' | h' | h' | h') <;> simp [h'] at distinct
  have subS : [ℓ₁,la,r,ℓ₂,a,b].Sublist [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b] :=
    (((((((List.Sublist.refl [ℓ₂,a,b]).cons vo).cons rs).cons h).cons ℓd).cons u).cons_cons r).cons_cons la
      |>.cons_cons ℓ₁
  have awayR : ∀ v ∈ R, ∀ e, e ∈ [u] ++ IO ∨ e ∈ [rs] ++ IO → e ∉ v.2.map Prod.fst := by
    intro v hv e he hp
    have hIO : e ∈ IO → False := fun hio => by
      rcases portsR v hv e hp with h' | h'
      · exact ioApart e hio (subS.subset h')
      · exact (apart e h').2 hio
    rcases portsR v hv e hp with h' | h'
    · rcases he with he | he <;> rcases List.mem_append.mp he with he | he
      · simp only [List.mem_singleton] at he; rw [he] at h'; exact uS h'
      · exact hIO he
      · simp only [List.mem_singleton] at he; rw [he] at h'; exact rsS h'
      · exact hIO he
    · rcases he with he | he <;> rcases List.mem_append.mp he with he | he
      · simp only [List.mem_singleton] at he; rw [he] at h'; exact (apart u h').1 (by simp)
      · exact (apart e h').2 he
      · simp only [List.mem_singleton] at he; rw [he] at h'; exact (apart rs h').1 (by simp)
      · exact (apart e h').2 he
  have strand1 : ∀ c' : ℕ → List ℕ, Valid T.alphabet.dim (word la) (c' la) → Valid T.alphabet.dim (word ℓ₁) (c' ℓ₁) →
      ∃ i j, c' la = [i] ∧ i < T.q ∧ c' ℓ₁ = [j] ∧ j < T.q := by
    intro c' hla hℓ
    obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim (wla ▸ hla)
    obtain ⟨j,cj,hj⟩ := valid_single T.alphabet.dim (w₁ ▸ hℓ)
    exact ⟨i,j,ci,(dim_strand T s) ▸ hi,cj,(dim_strand T s) ▸ hj⟩
  have uvo : u ≠ vo := fun e => by simp [e] at distinct
  have urs : u ≠ rs := fun e => by simp [e] at distinct
  have voR : vo ≠ r := fun e => by simp [e] at distinct
  have natOld : ∀ c' : ℕ → List ℕ,
      (fun y x => regionValue T.alphabet ws word IO (O.map (renameNode σ))
        (Function.update (Function.update c' vo y) rs x)) =
      (fun y x => regionValue T.alphabet ws word IO O (Function.update (Function.update c' u y) r x)) := by
    intro c'
    funext y x
    rw [renamed]
    refine agreeO _ _ (fun e he => ?_) ?_ ?_
    · rw [ioFix e he]
      simp [ioNe e he vo (by simp),ioNe e he rs (by simp),ioNe e he u (by simp),ioNe e he r (by simp)]
    · rw [σu]; simp [vors,ur]
    · rw [σr]; simp
  have renOld : ∀ c'' : ℕ → List ℕ, regionValue T.alphabet ws word IO O c'' =
      regionValue T.alphabet ws word IO (O.map (renameNode σ))
        (Function.update (Function.update c'' vo (c'' u)) rs (c'' r)) := by
    intro c''
    rw [renamed]
    refine agreeO _ _ (fun e he => ?_) ?_ ?_
    · rw [ioFix e he]; simp [ioNe e he vo (by simp),ioNe e he rs (by simp)]
    · rw [σu]; simp [vors]
    · rw [σr]; simp
  have stage₁ := regionValue_replace T.alphabet ws word [ℓ₂,vo,a,b] [ℓ₁,la,r] ([u] ++ IO) ([rs] ++ IO) R
    (stripNode (T.strip s) la vo u ℓ₁ :: O) (stripNode (T.strip s) la rs r ℓ₁ :: O.map (renameNode σ)) 1
    (by
      refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro (h' | h') <;> simp [h'] at distinct
      · simp only [List.mem_singleton]; intro h'; simp [h'] at distinct)
    awayR
    (fun c' valid => by
      obtain ⟨i,j,ci,hi,cj,hj⟩ := strand1 c' (valid la (Or.inr (by simp))) (valid ℓ₁ (Or.inr (by simp)))
      have vr : Valid T.alphabet.dim [(X.vacLetter ω,true)] (c' r) := wr ▸ valid r (Or.inr (by simp))
      have vY : Valid T.alphabet.dim Y (c' vo) := wvo ▸ valid vo (Or.inl (by simp))
      rw [one_mul]
      refine (T.natural_region s ws word la ℓ₁ r rs vo u IO (O.map (renameNode σ)) O Y [(X.vacLetter ω,true)]
        ndNat (fun e he hm => by
          refine ioApart e he ?_
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with h' | h' | h' | h' | h' | h' <;> simp [h'])
        (fun hu => by
          rcases portsσ u hu with h' | h' | h'
          · exact ioNe u h' u (by simp) rfl
          · exact uvo h'
          · exact urs h')
        wla w₁ wr wrs wvo wu oldY (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact X.letterOld s ω hω) c'
        (by rw [natOld c']; exact natural c') renOld i j ci hi cj hj vr vY).symm)
    c (fun e he => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact v₂
      · exact vvo
      · exact va
      · exact vb)
  rw [one_mul] at stage₁
  rw [stage₁]
  -- step 2: read the interior first
  have nodupI : ([ℓ₁,la,r] ++ ([rs] ++ IO)).Nodup := by
    refine List.nodup_append.mpr ⟨(ndFold.sublist (by simp)),List.nodup_cons.mpr ⟨fun h' => ioNe rs h' rs (by simp) rfl,
      ioNd⟩,?_⟩
    intro x hx y hy e
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [List.singleton_append,List.mem_cons] at hy
    rcases hy with hy | hy
    · rw [hy] at hx
      rcases hx with h' | h' | h' <;> simp [h'] at distinct
    · rcases hx with h' | h' | h' <;> exact ioNe x hy x (by simp [h']) rfl
  rw [regionValue_perm_internal T.alphabet ws word _ (List.perm_append_comm (l₁ := [ℓ₁,la,r]) (l₂ := [rs] ++ IO))
      nodupI c,
    regionValue_perm_nodes T.alphabet ws word _ (R := R ++ (stripNode (T.strip s) la rs r ℓ₁ :: O.map (renameNode σ)))
      (R' := O.map (renameNode σ) ++ [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)),stripNode (T.strip s) la rs r ℓ₁,
        vacuumNode ω r,cornerNode (T.L.corner s) ℓ₂ a b]) (by
      rw [hR,List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega) c]
  -- step 3: the vacuum fold
  refine regionValue_replace T.alphabet ws word [ℓ₂,a,b] ([rs] ++ IO) [ℓ₁,la,r] [ℓd,h] (O.map (renameNode σ))
    _ _ (X.vacScale ω : K) (List.nodup_cons.mpr ⟨fun h' => ioNe rs h' rs (by simp) rfl,ioNd⟩) ?_ ?_ c ?_
  · intro v hv e he hp
    have hx : e ∈ portList (O.map (renameNode σ)) := List.mem_flatMap.mpr ⟨v,hv,hp⟩
    have eS : e ∈ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b] := by
      rcases he with he | he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      · rcases he with h' | h' | h' <;> simp [h']
      · rcases he with h' | h' <;> simp [h']
    have eIn : e = ℓ₁ ∨ e = la ∨ e = r ∨ e = ℓd ∨ e = h := by
      rcases he with he | he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      · rcases he with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases he with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    rcases portsσ e hx with h' | h' | h'
    · exact ioNe e h' e eS rfl
    · rw [h'] at eIn
      rcases eIn with h'' | h'' | h'' | h'' | h'' <;> simp [h''] at distinct
    · rw [h'] at eIn
      rcases eIn with h'' | h'' | h'' | h'' | h'' <;> simp [h''] at distinct
  · intro c' valid
    exact T.vacuumFold_region s X ω hω ws word ℓ₁ ℓ₂ la rs r ℓd h a b X₁ X₂ ndFold
      (fun e he hm => by
        refine (apart e he).1 ?_
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with h' | h' | h' | h' | h' <;> simp [h'])
      w₁ wla w₂ wd wr wrs wa wb wh c' (valid ℓ₂ (Or.inl (by simp))) (valid rs (Or.inr (by simp)))
      (valid a (Or.inl (by simp))) (valid b (Or.inl (by simp)))
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact v₂
    · exact va
    · exact vb


/-- The renaming of the interior when a loop on a transparent interior leaves it: the loop ribbon `u` goes to the
outer ribbon `vo`. -/
def loopRename (u vo : ℕ) (e : ℕ) : ℕ := if e = u then vo else e

/-- **A loop around a transparent interior is the identity** (Lemma 14.11 with no vacuum of the strand of the
hub): the COPY node of the hub with the two ends `la`, `ℓ₁` of the loop and the loop strip on the interior `O`, which is
natural as a state for the passage of the strand of the hub, equal the COPY node without the loop and the interior
reading the outer ribbon `vo` of the strip. -/
theorem transparentLoop_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (ℓ₁ ℓ₂ la u vo : ℕ)
    (X₁ X₂ IO : List ℕ) (O : List MacroVertex) (Y : Word)
    (distinct : [ℓ₁,la,u,vo,ℓ₂].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,u] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂])
    (oPorts : ∀ e ∈ portList O, e ∈ IO ∨ e = u)
    (w₁ : word ℓ₁ = [(T.L.strand s,false)]) (wla : word la = [(T.L.strand s,false)])
    (w₂ : word ℓ₂ = [(T.L.strand s,false)])
    (wu : word u = Y) (wvo : word vo = Y) (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (natural : ∀ c : ℕ → List ℕ, IsNaturalState T.old.dim T.q (T.pass s) Y
      (fun y => regionValue T.alphabet ws word IO O (Function.update c u y)))
    (c : ℕ → List ℕ) (v₂ : Valid T.alphabet.dim (word ℓ₂) (c ℓ₂)) (vvo : Valid T.alphabet.dim (word vo) (c vo)) :
    regionValue T.alphabet ws word ([ℓ₁,la] ++ ([u] ++ IO))
        ([copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂))] ++ (stripNode (T.strip s) la vo u ℓ₁ :: O)) c =
      regionValue T.alphabet ws word IO
        (O.map (renameNode (loopRename u vo)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂))]) c := by
  have uvo : u ≠ vo := fun e => by simp [e] at distinct
  have ioNe : ∀ e ∈ IO, ∀ x ∈ [ℓ₁,la,u,vo,ℓ₂], e ≠ x := fun e he x hx h' => ioApart e he (h' ▸ hx)
  obtain ⟨x,cx,hx⟩ := valid_single T.alphabet.dim (w₂ ▸ v₂)
  set t : List ℕ → K := fun y => regionValue T.alphabet ws word IO O (Function.update c u y) with ht
  -- the interior read through the loop ribbon
  have agreeO : ∀ (c₁ c₂ : ℕ → List ℕ), (∀ e ∈ IO, c₁ e = c₂ e) → c₁ u = c₂ u →
      regionValue T.alphabet ws word IO O c₁ = regionValue T.alphabet ws word IO O c₂ := by
    intro c₁ c₂ hIO hu
    refine regionValue_eq_of_agree T.alphabet ws word O IO c₂ c₁ fun e he hp => ?_
    rcases oPorts e hp with h' | h'
    · exact absurd h' he
    · rw [h']; exact hu
  -- the right side
  have right : regionValue T.alphabet ws word IO
      (O.map (renameNode (loopRename u vo)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂))]) c =
      (if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) * t (c vo) := by
    have copyOut : ∀ c' e l, e ∈ IO → vertexTensor T.alphabet ws word (Function.update c' e l)
        (copyNode T.L (ℓ₂ :: (X₁ ++ X₂))) = vertexTensor T.alphabet ws word c' (copyNode T.L (ℓ₂ :: (X₁ ++ X₂))) := by
      intro c' e l he
      refine vertexTensor_update T.alphabet ws word c' _ e l fun hp => ?_
      simp only [copyNode,List.map_map,Function.comp_def,List.map_id',List.mem_cons,List.mem_append] at hp
      rcases hp with h' | h' | h'
      · exact ioNe e he ℓ₂ (by simp) h'
      · exact (apart e (List.mem_append_left _ h')).2 he
      · exact (apart e (List.mem_append_right _ h')).2 he
    unfold regionValue
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [show (fun c' => ((O.map (renameNode (loopRename u vo))).map (vertexTensor T.alphabet ws word c')).prod *
        vertexTensor T.alphabet ws word c' (copyNode T.L (ℓ₂ :: (X₁ ++ X₂)))) =
      fun c' => vertexTensor T.alphabet ws word c' (copyNode T.L (ℓ₂ :: (X₁ ++ X₂))) *
        ((O.map (renameNode (loopRename u vo))).map (vertexTensor T.alphabet ws word c')).prod from
      funext fun c' => mul_comm _ _,
      sumCol_mul_left T.alphabet.dim word IO _ _ (fun c' e l he => copyOut c' e l he)]
    have words : ∀ e, word (loopRename u vo e) = word e := by
      intro e; by_cases h' : e = u
      · simp [loopRename,h',wu,wvo]
      · simp [loopRename,h']
    have fix : ∀ e ∈ IO, loopRename u vo e = e := fun e he => by simp [loopRename,ioNe e he u (by simp)]
    have pre : ∀ y e, e ∈ IO → loopRename u vo y = e → y = e := by
      intro y e he hy
      by_cases h' : y = u
      · simp only [loopRename,h',↓reduceIte] at hy; exact absurd hy.symm (ioNe e he vo (by simp))
      · simpa [loopRename,h'] using hy
    have ren := T.regionValue_map_rename ws word (loopRename u vo) words IO O c fix pre
    unfold regionValue at ren
    rw [ren,vertexTensor_copyNode T.physical]
    simp only [List.flatMap_cons,List.flatMap_append,cx,List.singleton_append]
    congr 1
    refine agreeO _ _ (fun e he => ?_) ?_
    · simp [fix e he,Function.update_of_ne (ioNe e he u (by simp))]
    · simp [loopRename]
  rw [right]
  -- the left side
  unfold regionValue
  rw [show [ℓ₁,la] ++ ([u] ++ IO) = ℓ₁ :: la :: (u :: IO) from rfl,
    sumCol_cons_single T.alphabet.dim word ℓ₁ _ w₁]
  simp only [sumCol_cons_single T.alphabet.dim word la _ wla,List.singleton_append,List.map_append,List.prod_append,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have inner : ∀ i j : Fin (T.alphabet.dim (T.L.strand s)),
      sumCol T.alphabet.dim word (u :: IO) (fun c' => vertexTensor T.alphabet ws word c'
          (copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂))) *
        (vertexTensor T.alphabet ws word c' (stripNode (T.strip s) la vo u ℓ₁) *
          (O.map (vertexTensor T.alphabet ws word c')).prod))
        (Function.update (Function.update c ℓ₁ [i.val]) la [j.val]) =
      (if AllEqual (i.val :: x :: (X₁.flatMap c ++ j.val :: X₂.flatMap c)) then (1 : K) else 0) *
        (if i.val = j.val then t (c vo) else 0) := by
    intro i j
    set c₀ := Function.update (Function.update c ℓ₁ [i.val]) la [j.val] with hc₀
    have copyOut : ∀ c' e l, e ∈ u :: IO → vertexTensor T.alphabet ws word (Function.update c' e l)
        (copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂))) =
          vertexTensor T.alphabet ws word c' (copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂))) := by
      intro c' e l he
      refine vertexTensor_update T.alphabet ws word c' _ e l fun hp => ?_
      simp only [copyNode,List.map_map,Function.comp_def,List.map_id',List.mem_cons,List.mem_append] at hp
      rcases List.mem_cons.mp he with he | he
      · rw [he] at hp
        rcases hp with h' | h' | h' | h' | h'
        · simp [h'] at distinct
        · simp [h'] at distinct
        · exact (apart u (List.mem_append_left _ h')).1 (by simp)
        · simp [h'] at distinct
        · exact (apart u (List.mem_append_right _ h')).1 (by simp)
      · rcases hp with h' | h' | h' | h' | h'
        · exact ioNe e he ℓ₁ (by simp) h'
        · exact ioNe e he ℓ₂ (by simp) h'
        · exact (apart e (List.mem_append_left _ h')).2 he
        · exact ioNe e he la (by simp) h'
        · exact (apart e (List.mem_append_right _ h')).2 he
    rw [sumCol_mul_left T.alphabet.dim word (u :: IO) _ _ (fun c' e l he => copyOut c' e l he)]
    congr 1
    · rw [vertexTensor_copyNode T.physical]
      have k₁ : X₁.flatMap c₀ = X₁.flatMap c := List.flatMap_congr fun e he => by
        have := (apart e (List.mem_append_left _ he)).1
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at this
        simp [hc₀,this.1,this.2.1]
      have k₂ : X₂.flatMap c₀ = X₂.flatMap c := List.flatMap_congr fun e he => by
        have := (apart e (List.mem_append_right _ he)).1
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at this
        simp [hc₀,this.1,this.2.1]
      have c₀ℓ₁ : c₀ ℓ₁ = [i.val] := by
        have : ℓ₁ ≠ la := fun e => by simp [e] at distinct
        simp [hc₀,this]
      have c₀la : c₀ la = [j.val] := by simp [hc₀]
      have c₀ℓ₂ : c₀ ℓ₂ = [x] := by
        have e1 : ℓ₂ ≠ la := fun e => by simp [e] at distinct
        have e2 : ℓ₂ ≠ ℓ₁ := fun e => by simp [e] at distinct
        simp [hc₀,e1,e2,cx]
      simp only [List.flatMap_cons,List.flatMap_append,c₀ℓ₁,c₀la,c₀ℓ₂,k₁,k₂,List.singleton_append,List.cons_append,
        List.nil_append]
    · -- the loop strip on the interior
      simp only [sumCol,wu]
      have stripVal : ∀ y : List ℕ, Valid T.alphabet.dim Y y →
          vertexTensor T.alphabet ws word (Function.update c₀ u y) (stripNode (T.strip s) la vo u ℓ₁) =
            wordBlock T.q (T.pass s) Y i.val j.val (c vo) y := by
        intro y vy
        have voℓ₁ : vo ≠ ℓ₁ := fun e => by simp [e] at distinct
        have vola : vo ≠ la := fun e => by simp [e] at distinct
        have ℓ₁u : ℓ₁ ≠ u := fun e => by simp [e] at distinct
        have lau : la ≠ u := fun e => by simp [e] at distinct
        have ℓ₁la : ℓ₁ ≠ la := fun e => by simp [e] at distinct
        exact T.vertexTensor_strip ws word _ s la vo u ℓ₁ Y j.val i.val (c vo) y wla w₁ wvo wu
          (by simp [hc₀,lau]) (by simp [hc₀,ℓ₁u,ℓ₁la]) (by simp [hc₀,Ne.symm uvo,voℓ₁,vola])
          (by simp) (valid_length (wvo ▸ vvo)) (valid_length vy)
      have stripOut : ∀ (c' : ℕ → List ℕ) (e : ℕ) (l : List ℕ), e ∈ IO →
          vertexTensor T.alphabet ws word (Function.update c' e l) (stripNode (T.strip s) la vo u ℓ₁) =
            vertexTensor T.alphabet ws word c' (stripNode (T.strip s) la vo u ℓ₁) := by
        intro c' e l he
        refine vertexTensor_update T.alphabet ws word c' _ e l fun hp => ?_
        simp only [stripNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with h' | h' | h' | h'
        · exact ioNe e he la (by simp) h'
        · exact ioNe e he vo (by simp) h'
        · exact ioNe e he ℓ₁ (by simp) h'
        · exact ioNe e he u (by simp) h'
      have step : ∀ y : List ℕ, Valid T.alphabet.dim Y y →
          sumCol T.alphabet.dim word IO (fun c' => vertexTensor T.alphabet ws word c' (stripNode (T.strip s) la vo u ℓ₁) *
            (O.map (vertexTensor T.alphabet ws word c')).prod) (Function.update c₀ u y) =
          wordBlock T.q (T.pass s) Y i.val j.val (c vo) y * t y := by
        intro y vy
        rw [sumCol_mul_left T.alphabet.dim word IO _ _ (fun c' e l he => stripOut c' e l he),stripVal y vy]
        congr 1
        show regionValue T.alphabet ws word IO O (Function.update c₀ u y) = t y
        refine agreeO _ _ (fun e he => ?_) (by simp)
        have := ioNe e he
        simp [hc₀,this u (by simp),this ℓ₁ (by simp),this la (by simp)]
      rw [sumOver_congr T.alphabet.dim Y step,sumOver_old_dim T Y oldY]
      have hi : i.val < T.q := (dim_strand T s) ▸ i.isLt
      have hj : j.val < T.q := (dim_strand T s) ▸ j.isLt
      rw [natural c j.val i.val hj hi (c vo) (T.valid_old_dim oldY (wvo ▸ vvo))]
  simp only [inner]
  have ind : ∀ i j : ℕ, (if AllEqual (i :: x :: (X₁.flatMap c ++ j :: X₂.flatMap c)) then (1 : K) else 0) =
      if i = x then (if j = x then (if AllEqual (x :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) else 0)
      else 0 := by
    intro i j
    by_cases hi : i = x <;> by_cases hj : j = x <;>
      simp [allEqual_cons_cons_iff,ReplayTable.allEqual_cons_middle_iff,hi,hj]
  simp only [ind]
  rw [sum_fin_single x hx _ fun i hi => by simp [hi]]
  simp only [↓reduceIte]
  rw [sum_fin_single x hx _ fun j hj => by simp [hj]]
  simp

end ReplayTable

end SymPlGH.Record.Direct
