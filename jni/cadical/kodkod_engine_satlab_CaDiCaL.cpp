#include <jni.h>
#include "cadical.hpp"

using CaDiCaL::Solver;

extern "C" {

JNIEXPORT jlong JNICALL Java_kodkod_engine_satlab_CaDiCaL_make(JNIEnv *, jclass) {
  Solver *solver = new Solver();
  // The solver must print nothing, to avoid interfering with Pardinus's communication 
  // with its caller (e.g., Forge via stdout).
  solver->set("quiet", 1);
  return (jlong) solver;
}

JNIEXPORT void JNICALL Java_kodkod_engine_satlab_CaDiCaL_free(JNIEnv *, jobject, jlong solver) {
  delete (Solver *) solver;
}

JNIEXPORT void JNICALL Java_kodkod_engine_satlab_CaDiCaL_addVariables(JNIEnv *, jobject, jlong solver, jint numVars) {
  Solver *s = (Solver *) solver;
  s->resize(s->vars() + numVars);
}

JNIEXPORT jboolean JNICALL Java_kodkod_engine_satlab_CaDiCaL_addClause(JNIEnv *env, jobject, jlong solver, jintArray clause) {
  Solver *s = (Solver *) solver;
  jsize length = env->GetArrayLength(clause);
  jint *buf = env->GetIntArrayElements(clause, JNI_FALSE);
  for (jsize i = 0; i < length; ++i) s->add(buf[i]);
  s->add(0);
  env->ReleaseIntArrayElements(clause, buf, JNI_ABORT);
  return JNI_TRUE;
}

JNIEXPORT jboolean JNICALL Java_kodkod_engine_satlab_CaDiCaL_solve(JNIEnv *, jobject, jlong solver) {
  return ((Solver *) solver)->solve() == 10;
}

JNIEXPORT jboolean JNICALL Java_kodkod_engine_satlab_CaDiCaL_valueOf(JNIEnv *, jobject, jlong solver, jint var) {
  return ((Solver *) solver)->val(var) > 0;
}

JNIEXPORT jboolean JNICALL Java_kodkod_engine_satlab_CaDiCaL_setOption(JNIEnv *env, jobject, jlong solver, jstring name, jint val) {
  const char *n = env->GetStringUTFChars(name, 0);
  bool ok = ((Solver *) solver)->set(n, val);
  env->ReleaseStringUTFChars(name, n);
  return ok;
}

JNIEXPORT void JNICALL Java_kodkod_engine_satlab_CaDiCaL_phase(JNIEnv *, jobject, jlong solver, jint lit) {
  ((Solver *) solver)->phase(lit);
}

}
