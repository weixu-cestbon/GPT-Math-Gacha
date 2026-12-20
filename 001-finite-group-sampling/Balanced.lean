import Mathlib
namespace Balanced
open Finset
variable {G : Type*} [Group G] {n p : ℕ}
abbrev Pt (G : Type*) (n : ℕ) := Fin (n+1) → G
abbrev T (G : Type*) (n p : ℕ) := Pt G n → ZMod p
def total (x : Pt G n) : G := (List.ofFn x).prod
def tr (a : G) (h : Fin n → G) (x : Pt G n) : Pt G n := fun i =>
  (@Fin.cons _ (fun _ => G) a h i) * x i * (@Fin.snoc _ (fun _ => G) h (1 : G) i)⁻¹

theorem tr0 (a : G) (h : Fin 0 → G) (x : Pt G 0) :
    tr a h x 0 = a * x 0 := by
  have e : @Fin.snoc _ (fun _ => G) h (1 : G) (0 : Fin 1) = 1 := by rw [show (0:Fin 1)=Fin.last 0 by decide,Fin.snoc_last]
  simp [tr,e]
theorem trHead (a b : G) (h : Fin n → G) (x : Pt G (n+1)) :
    tr a (@Fin.cons _ (fun _ => G) b h) x 0 = a * x 0 * b⁻¹ := by
  unfold tr
  rw [← Fin.cons_snoc_eq_snoc_cons]
  simp

theorem trTail (a b : G) (h : Fin n → G) (x : Pt G (n+1)) :
    Fin.tail (tr a (@Fin.cons _ (fun _ => G) b h) x) = tr b h (Fin.tail x) := by
  funext i
  unfold tr
  rw [← Fin.cons_snoc_eq_snoc_cons]
  simp [Fin.tail]

theorem prod_step (x : Pt G (n+1)) : total x=x 0*total (Fin.tail x) := by
  simp [total,List.ofFn_succ,Fin.tail]
theorem prod_zero (x : Pt G 0) : total x=x 0 := by
  simp [total,List.ofFn_succ]
theorem action_product (x : Pt G n) (a : G) (h : Fin n → G) :
    total (tr a h x) = a * total x := by
  induction n generalizing a with
  | zero => simp only [prod_zero,tr0]
  | succ n ih =>
    obtain ⟨b,u,rfl⟩ := Fin.exists_cons h
    rw [prod_step,trHead,trTail,ih,prod_step x]
    group

theorem transitive (x y : Pt G n) (a : G) (ht : total y = a * total x) :
    ∃ h, tr a h x = y := by
  induction n generalizing a with
  | zero =>
    simp only [prod_zero] at ht
    refine ⟨1,?_⟩
    funext i
    rw [show i=0 by omega,tr0,ht]
  | succ n ih =>
    rw [prod_step,prod_step] at ht
    let b := (y 0)⁻¹ * a * x 0
    have sub : total (Fin.tail y)=b*total (Fin.tail x) := by
      apply mul_left_cancel (a:=y 0)
      rw [ht]
      dsimp [b];group
    obtain ⟨u,hu⟩ := ih (Fin.tail x) (Fin.tail y) b sub
    refine ⟨@Fin.cons _ (fun _ => G) b u, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => rw [trHead];dsimp [b];group
    | succ i =>
      change Fin.tail (tr a (@Fin.cons _ (fun _ => G) b u) x) i = Fin.tail y i
      rw [trTail,hu]

theorem t_one (x : Pt G n) : tr 1 1 x=x := by
  funext i
  have L : @Fin.cons _ (fun _ => G) (1:G) (1:Fin n→G) i=1 := by
    cases i using Fin.cases <;> simp
  have R : @Fin.snoc _ (fun _ => G) (1:Fin n→G) (1:G) i=1 := by
    cases i using Fin.lastCases <;> simp
  simp [tr,L,R]

theorem t_mul (x : Pt G n) (h k : Fin n → G) :
    tr 1 h (tr 1 k x) = tr 1 (h*k) x := by
  funext i
  have L : @Fin.cons _ (fun _ => G) (1:G) (h*k) i= @Fin.cons _ (fun _ => G) (1:G) h i * @Fin.cons _ (fun _ => G) (1:G) k i := by
    cases i using Fin.cases <;> simp
  have R : @Fin.snoc _ (fun _ => G) (h*k) (1:G) i=@Fin.snoc _ (fun _ => G) h (1:G) i * @Fin.snoc _ (fun _ => G) k (1:G) i := by
    cases i using Fin.lastCases <;> simp
  unfold tr
  rw [L,R]
  group

#print axioms action_product
#print axioms transitive
#print axioms t_one
#print axioms t_mul

def Faces (f : T G n p) : Prop :=
  ∃ u : Fin (n+1) → T G n p,
  (∀ i x y, (∀ j, j ≠ i → x j=y j) → u i x=u i y) ∧
  ∀ x, f x = ∑ i, u i x

def Space (n p : ℕ) (S : Set G) : Submodule (ZMod p) (T G n p) where
  carrier := {f | Faces f ∧ ∀ x, total x ∈ S → f x=0}
  add_mem' := by
    rintro f g ⟨⟨u,hu,eu⟩,zf⟩ ⟨⟨v,hv,ev⟩,zg⟩
    constructor
    · refine ⟨fun i x => u i x+v i x,?_,?_⟩
      · intro i x y e
        simp only [hu i x y e,hv i x y e]
      · intro x
        rw [Pi.add_apply,eu,ev,sum_add_distrib]
    · intro x hx
      simp only [Pi.add_apply,zf x hx,zg x hx,add_zero]
  zero_mem' := by
    exact ⟨⟨fun _ _ => 0,fun _ _ _ _ => rfl,by intro x;simp⟩,fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨⟨u,hu,eu⟩,zf⟩
    constructor
    · refine ⟨fun i x => c*u i x,?_,?_⟩
      · intro i x y h
        simp only [hu i x y h]
      · intro x
        rw [Pi.smul_apply,smul_eq_mul,eu,mul_sum]
    · intro x hx
      simp only [Pi.smul_apply,zf x hx,smul_zero]

variable {S : Set G}
theorem closed_act {f : T G n p} (hf : f ∈ Space n p S) (a : Fin n→G) :
    (fun x => f (tr 1 a x)) ∈ Space n p S := by
  change Faces f ∧ (∀ x, total x ∈ S → f x=0) at hf
  obtain ⟨⟨u,hu,eu⟩,gone⟩ := hf
  refine ⟨⟨fun i x => u i (tr 1 a x),?_,fun x => eu _⟩,?_⟩
  · intro i x y eq
    apply hu
    intro j ne
    simp only [tr,eq j ne]
  · intro x hx
    apply gone
    simpa only [action_product,one_mul] using hx

@[instance_reducible] def groupOp (n p : ℕ) (S : Set G) : MulAction (Fin n → G) (Space n p S) where
  smul h f := ⟨fun x => f.val (tr 1 h⁻¹ x),closed_act f.property h⁻¹⟩
  one_smul f := by
    apply Subtype.ext
    funext x
    change f.val (tr 1 (1:Fin n→G)⁻¹ x)=f.val x
    rw [inv_one,t_one]
  mul_smul a b f := by
    apply Subtype.ext
    funext x
    change f.val (tr 1 (a*b)⁻¹ x)=f.val (tr 1 b⁻¹ (tr 1 a⁻¹ x))
    rw [t_mul,mul_inv_rev]

variable [Finite G] [Fact p.Prime]
theorem pi_pg (h : IsPGroup p G) (n : ℕ) : IsPGroup p (Fin n → G) := by
  obtain ⟨r,e⟩ := IsPGroup.iff_card.mp h
  exact IsPGroup.of_card (n:=r*n) (by rw [Nat.card_fun,e,Nat.card_fin,pow_mul])

theorem point (h : IsPGroup p G) (f : T G n p) (hf : f ∈ Space n p S) (ne : f≠0) :
    ∃ g : T G n p, g ∈ Space n p S ∧ g≠0 ∧ ∀ x y, total x=total y → g x=g y := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let : Nontrivial (Space n p S) := ⟨⟨⟨f,hf⟩,0,fun e=>ne (congrArg Subtype.val e)⟩⟩
  letI : MulAction (Fin n → G) (Space n p S) := groupOp n p S
  have div : p ∣ Nat.card (Space n p S) := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]
    exact dvd_pow_self p (ne_of_gt (Module.finrank_pos (R:=ZMod p) (M:=Space n p S)))
  have z : (0:Space n p S) ∈ MulAction.fixedPoints (Fin n → G) (Space n p S) := by
    exact MulAction.mem_fixedPoints.mpr fun _ => Subtype.ext (by funext;rfl)
  obtain ⟨b,hb,bne⟩ := (pi_pg h n).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (Space n p S) div z
  refine ⟨b.val,b.property,fun e => bne (Subtype.ext e.symm),?_⟩
  intro x y e
  obtain ⟨k,hh⟩ := transitive x y (1:G) (by rw [one_mul,e])
  have a := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hb k⁻¹)
  have w := congrFun a x
  change b.val (tr 1 (k⁻¹)⁻¹ x) = b.val x at w
  rw [inv_inv,hh] at w
  exact w.symm

def Determine (n p : ℕ) (S : Set G) : Prop := ∀ f ∈ Space n p S, f = 0
def Detect (n p : ℕ) (S : Set G) : Prop :=
  ∀ v : G → ZMod p, Faces (fun x : Pt G n => v (total x)) → (∀ t ∈ S, v t=0) → v=0

def rep (n : ℕ) (a : G) : Pt G n := Fin.cons a (fun _ => 1)
theorem rep_total (n : ℕ) (a : G) : total (rep n a)=a := by
  simp [total,rep,List.ofFn_succ]

theorem detect_iff (h : IsPGroup p G) (S : Set G) (n : ℕ) :
    Determine n p S ↔ Detect n p S := by
  constructor
  · intro d v hv hvS
    have hg : (fun x : Pt G n => v (total x)) ∈ Space n p S :=
       ⟨hv,fun x e => hvS _ e⟩
    funext a
    have eq := congrFun (d _ hg) (rep n a)
    simpa only [rep_total,Pi.zero_apply] using eq
  · intro fail f hf
    by_contra ne
    obtain ⟨g,hg,gn,F⟩ := point h f hf ne
    let v := fun a => g (rep n a)
    have rel : (fun x : Pt G n => v (total x)) = g := by
      funext x
      exact F _ _ (rep_total n (total x))
    have hv : Faces (fun x : Pt G n => v (total x)) := by rw [rel];exact hg.1
    have vv := fail v hv (by
      intro t ht
      exact hg.2 (rep n t) (by rwa [rep_total]))
    rw [vv] at rel
    exact gn rel.symm
#print axioms closed_act
#print axioms pi_pg
#print axioms point
#print axioms detect_iff

section Slice
def Drop (f : T G (n+1) p) (a : G) (y : Pt G n) : ZMod p :=
 f (@Fin.cons _ (fun _ => G) a y) - f (@Fin.cons _ (fun _ => G) 1 y)

theorem small_faces (v : G → ZMod p) :
    Faces (fun x : Pt G 0 => v (total x)) ↔ ∀ a, v a = v 1 := by
  constructor
  · rintro ⟨u,hu,eu⟩ a
    have e (a : G) : v a=u 0 (rep 0 a) := by
      have t := eu (rep 0 a)
      simp only [rep_total] at t
      rw [Fin.sum_univ_succ] at t
      simpa using t
    rw [e a,e 1]
    apply hu
    intro j ne
    exact False.elim (ne (by omega))
  · intro h
    refine ⟨fun _ _ => v 1,fun _ _ _ _ => rfl, ?_⟩
    intro x
    rw [Fin.sum_univ_succ]
    simpa using h (total x)

theorem peel (f : T G (n+1) p) :
    Faces f ↔ ∀ a, Faces (Drop f a) := by
  classical
  let addHd (a : G) (y : Pt G n) : Pt G (n+1) := Fin.cons a y
  constructor
  · rintro ⟨u,hu,eu⟩ a
    refine ⟨fun i y => u i.succ (addHd a y) - u i.succ (addHd 1 y),?_,?_⟩
    · intro i y z eq
      have e (b : G) : u i.succ (addHd b y) = u i.succ (addHd b z) := by
        apply hu
        intro j ne
        cases j using Fin.cases with
        | zero => simp [addHd]
        | succ j =>
          have h : j≠i := fun r => ne (congrArg Fin.succ r)
          simp [addHd,eq j h]
      dsimp only
      rw [e a,e 1]
    · intro y
      have e : u 0 (addHd a y) = u 0 (addHd 1 y) := by
        apply hu
        intro j ne
        cases j using Fin.cases with
        | zero => exact False.elim (ne rfl)
        | succ j => simp [addHd]
      change f (addHd a y) - f (addHd 1 y) = _
      rw [eu,eu,Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => u i (addHd 1 y)),e,add_sub_add_left_eq_sub,sum_sub_distrib]
  · intro h
    unfold Faces at h
    choose u hu eu using h
    let g (i : Fin (n+1)) (x : Pt G (n+1)) : ZMod p :=
      u (x 0) i (Fin.tail x)
    let v : Fin (n+2) → T G (n+1) p :=
      Fin.cons (fun x => f (addHd 1 (Fin.tail x))) g
    refine ⟨v,?_,?_⟩
    · intro i x y eq
      cases i using Fin.cases with
      | zero =>
        have e : Fin.tail x=Fin.tail y := by
          funext j
          exact eq j.succ (Fin.succ_ne_zero _)
        simp [v,e]
      | succ i =>
        have e : x 0=y 0 := eq 0 (Ne.symm (Fin.succ_ne_zero _))
        simp only [v,Fin.cons_succ,g,e]
        apply hu
        intro j ne
        exact eq j.succ fun h => ne (Fin.succ_injective _ h)
    · intro x
      rw [Fin.sum_univ_succ]
      simp only [v,Fin.cons_zero,Fin.cons_succ,g]
      rw [← eu (x 0) (Fin.tail x)]
      unfold Drop
      rw [Fin.cons_self_tail]
      change f x = f (addHd 1 (Fin.tail x)) + (f x - f (addHd 1 (Fin.tail x)))
      abel

def diff (a : G) (v : G → ZMod p) : G → ZMod p := fun b => v (a*b) - v b

theorem slice_prod (a : G) (v : G → ZMod p) :
    Drop (fun x : Pt G (n+1) => v (total x)) a =
    (fun y : Pt G n => diff a v (total y)) := by
  funext y
  simp [Drop,prod_step,diff]

theorem peel_prod (v : G → ZMod p) :
    Faces (fun x : Pt G (n+1) => v (total x)) ↔
     ∀ a, Faces (fun y : Pt G n => diff a v (total y)) := by
  rw [peel]
  simp only [slice_prod]
#print axioms small_faces
#print axioms peel
#print axioms slice_prod
#print axioms peel_prod
end Slice

section Algebra
noncomputable section
open Submodule
abbrev KA (p : ℕ) (G : Type*) [Group G] := MonoidAlgebra (ZMod p) G
abbrev Ev (p : ℕ) (G : Type*) [Group G] := KA p G →ₗ[ZMod p] ZMod p

def basisEl (p : ℕ) : G →* KA p G := MonoidAlgebra.of (ZMod p) G
def lin (v : G → ZMod p) : Ev p G := (MonoidAlgebra.basis G (ZMod p)).constr (ZMod p) v
theorem lin_on (v : G → ZMod p) (a : G) : lin v (basisEl p a) = v a := by
  change ((MonoidAlgebra.basis G (ZMod p)).constr (ZMod p) v)
      ((MonoidAlgebra.basis G (ZMod p)) a) = _
  rw [Module.Basis.constr_basis]
theorem lin_unique (l : Ev p G) :
    lin (fun a => l (basisEl p a)) = l := by
  apply (MonoidAlgebra.basis G (ZMod p)).ext
  intro i
  exact lin_on _ i

def J (p : ℕ) (G : Type*) [Group G] : Submodule (ZMod p) (KA p G) :=
  span (ZMod p) (Set.range fun a : G => basisEl p a-1)

theorem lin_move (v : G → ZMod p) (a : G) (w : KA p G) :
    lin (diff a v) w = lin v ((basisEl p a - 1) * w) := by
  induction w using MonoidAlgebra.induction_on with
  | of b =>
    change lin (diff a v) (basisEl p b) = lin v ((basisEl p a - 1) * (basisEl p b))
    rw [sub_mul,one_mul,← map_mul,map_sub,lin_on,lin_on,lin_on]
    rfl
  | add x y hx hy => rw [map_add,hx,hy,mul_add,map_add]
  | smul r x hx => rw [map_smul,hx,mul_smul_comm,map_smul]

theorem aug_ker : J p G = LinearMap.ker (lin (fun _ : G => (1 : ZMod p))) := by
  let e : Ev p G := lin (fun _ => 1)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change lin (fun _ : G => (1:ZMod p)) (basisEl p a - 1) = 0
    rw [map_sub,lin_on,← map_one (basisEl p),lin_on,sub_self]
  · have strip (x : KA p G) : x - (e x) • (1 : KA p G) ∈ J p G := by
      induction x using MonoidAlgebra.induction_on with
      | of a =>
        change basisEl p a - (lin (fun _ : G => (1:ZMod p)) (basisEl p a)) • 1 ∈ J p G
        rw [lin_on, one_smul]
        exact subset_span ⟨a,rfl⟩
      | add x y hx hy =>
        rw [map_add,add_smul,add_sub_add_comm]
        exact add_mem hx hy
      | smul r x hx =>
        rw [map_smul,smul_assoc,←smul_sub]
        exact (J p G).smul_mem r hx
    intro x hx
    have z : e x=0 := hx
    simpa only [z,zero_smul,sub_zero] using strip x
#print axioms lin_on
#print axioms lin_unique
#print axioms lin_move
#print axioms aug_ker

theorem move_step (v : G → ZMod p) (W : Submodule (ZMod p) (KA p G)) :
    J p G * W ≤ LinearMap.ker (lin v) ↔ ∀ a, W ≤ LinearMap.ker (lin (diff a v)) := by
  conv_lhs => rw [J,← Submodule.span_eq W,Submodule.span_mul_span,Submodule.span_le]
  constructor
  · intro h a w hw
    rw [LinearMap.mem_ker, lin_move]
    exact h ⟨_,⟨a,rfl⟩,w,hw,rfl⟩
  · rintro h _ ⟨_,⟨a,rfl⟩,w,hw,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker,←lin_move]
    exact h a hw

theorem faces_ker (n : ℕ) (v : G → ZMod p) :
    Faces (fun x : Pt G n => v (total x)) ↔
    (J p G)^(n+1) ≤ LinearMap.ker (lin v) := by
  induction n generalizing v with
  | zero =>
    rw [small_faces,pow_one,J,Submodule.span_le]
    constructor
    · rintro h _ ⟨a,rfl⟩
      change lin v (basisEl p a - 1) = 0
      rw [map_sub,lin_on,← map_one (basisEl p),lin_on,sub_eq_zero]
      exact h a
    · intro h a
      have hh : lin v (basisEl p a - 1) = 0 := h ⟨a,rfl⟩
      rwa [map_sub,lin_on,← map_one (basisEl p),lin_on,sub_eq_zero] at hh
  | succ n ih =>
    rw [peel_prod,pow_succ',move_step]
    exact forall_congr' (fun a => ih _)

theorem determine_span (h : IsPGroup p G) (S : Set G) (n : ℕ) :
    Determine n p S ↔
    (J p G)^(n+1) ⊔ span (ZMod p) (basisEl p '' S) = ⊤ := by
  rw [detect_iff h]
  constructor
  · intro hv
    by_contra hne
    obtain ⟨l,ne,le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    obtain ⟨j,s⟩ := sup_le_iff.mp le
    let v := fun a => l (basisEl p a)
    have ev : lin v=l := lin_unique l
    have vv : v=0 := hv v ((faces_ker n v).mpr (by rw [ev];exact j)) (by
      intro a ha
      exact s (subset_span ⟨a,ha,rfl⟩))
    apply ne
    apply (MonoidAlgebra.basis G (ZMod p)).ext
    intro a
    exact congrFun vv a
  · intro eq v hf hS
    have z : span (ZMod p) (basisEl p '' S) ≤ LinearMap.ker (lin v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker,lin_on,hS a ha]
    have hl : (⊤ : Submodule (ZMod p) (KA p G)) ≤ LinearMap.ker (lin v) := by
      rw [← eq]
      exact sup_le ((faces_ker n v).mp hf) z
    funext a
    have y : lin v (basisEl p a) = 0 := hl (mem_top)
    exact (lin_on v a).symm.trans y

theorem determine_quotient (h : IsPGroup p G) (S : Set G) (n : ℕ) :
    Determine n p S ↔
    span (ZMod p) (((J p G)^(n+1)).mkQ '' (basisEl p '' S)) = ⊤ := by
  rw [determine_span h, ← Submodule.map_span,Submodule.map_mkQ_eq_top]
#print axioms move_step
#print axioms faces_ker
#print axioms determine_span
#print axioms determine_quotient

end
end Algebra
end Balanced
