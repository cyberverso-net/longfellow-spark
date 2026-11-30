pragma SPARK_Mode (On);

package body Catalogue_Values is

   --------------
   -- Add_Term --
   --------------

   procedure Add_Term
     (A  : in out Value;
      M  : Monomial;
      C  : Element;
      Ok : out Boolean)
   is
      F : Natural := 0;
   begin
      Ok := True;
      if C = Zero then
         return;
      end if;
      for I in 1 .. A.N loop
         if A.T (I).M = M then
            F := I;
            exit;
         end if;
         pragma Loop_Invariant (F = 0);
         pragma Loop_Invariant (for all J in 1 .. I => A.T (J).M /= M);
      end loop;
      if F = 0 then
         if A.N = Max_Value_Terms then
            Ok := False;
            return;
         end if;
         A.N := A.N + 1;
         A.T (A.N) := (M => M, C => C);
      elsif CP."+" (A.T (F).C, C) = Zero then
         --  The term goes: the last term takes its place.
         A.T (F) := A.T (A.N);
         A.T (A.N) := (M => Unit, C => Zero);
         A.N := A.N - 1;
      else
         A.T (F).C := CP."+" (A.T (F).C, C);
      end if;
   end Add_Term;

   ---------
   -- Add --
   ---------

   procedure Add
     (A, B : Value;
      R    : out Value;
      Ok   : out Boolean)
   is
   begin
      R := A;
      Ok := True;
      for I in 1 .. B.N loop
         Add_Term (R, B.T (I).M, B.T (I).C, Ok);
         exit when not Ok;
         pragma Loop_Invariant (Valid (R));
      end loop;
   end Add;

   -----------
   -- Scale --
   -----------

   procedure Scale
     (K  : Element;
      A  : Value;
      R  : out Value;
      Ok : out Boolean)
   is
   begin
      R := Zero_Value;
      Ok := True;
      for I in 1 .. A.N loop
         Add_Term (R, A.T (I).M, CP."*" (K, A.T (I).C), Ok);
         exit when not Ok;
         pragma Loop_Invariant (Valid (R));
      end loop;
   end Scale;

   --------------
   -- Mul_Mono --
   --------------

   procedure Mul_Mono
     (A, B : Monomial;
      R    : out Monomial;
      Ok   : out Boolean)
   is
   begin
      R := A;
      if A.D + B.D > Max_Degree then
         Ok := False;
         return;
      end if;
      Ok := True;
      for I in 1 .. B.D loop
         pragma Loop_Invariant (Valid (R) and then R.D = A.D + I - 1);
         R := Ins_M (R, B.V (I));
      end loop;
   end Mul_Mono;

   ---------
   -- Mul --
   ---------

   procedure Mul
     (A, B : Value;
      R    : out Value;
      Ok   : out Boolean;
      Deep : out Boolean)
   is
      M : Monomial;
   begin
      R := Zero_Value;
      Ok := True;
      Deep := False;
      for I in 1 .. A.N loop
         for J in 1 .. B.N loop
            Mul_Mono (A.T (I).M, B.T (J).M, M, Ok);
            if not Ok then
               Deep := True;
               return;
            end if;
            Add_Term (R, M, CP."*" (A.T (I).C, B.T (J).C), Ok);
            if not Ok then
               return;
            end if;
            pragma Loop_Invariant (Valid (R) and then Ok and then not Deep);
         end loop;
         pragma Loop_Invariant (Valid (R) and then Ok and then not Deep);
      end loop;
   end Mul;

   -------------
   -- To_Poly --
   -------------

   procedure To_Poly (A : Value; P : in out Poly) is
   begin
      for I in 1 .. A.N loop
         P.T (I) := A.T (I);
         pragma Loop_Invariant
           (for all J in 1 .. I => P.T (J) = A.T (J));
      end loop;
      P.N := A.N;
   end To_Poly;

end Catalogue_Values;
